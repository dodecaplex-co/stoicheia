import V1.Controls.X09
import V1.Controls.A59
import V1.Controls.Registry

/-!
# `v1 wholebook collect`: counted Book I reads become release evidence

`v1 wholebook collect FOLDER RESULTS --read-set FILE --read-copy-policy FILE --out OUT
 [--resumed ROLE=PATH]...`

Reads make_read_folder.sh's READ-RECORD.txt, prompts.sha256 and role/PROMPT.md,
and the launchers' first start lines and role/task/ANSWER.md. R756 permits a chosen
resumed Opus or Astra answer, and R796.1 a chosen resumed Neon answer; the start remains
the original launch's. Astra's start names the machine it ran on (vm_proof.sh: `on <VM>`).
The final block is read by Score.parseReaderText, including its strict JSON reader.
An incomplete, sampled, preview, misidentified or differently bound read is refused.
The final JSON must say kind: "gate" and bind read_copy_policy_sha256 to the
read-copy policy file's bytes.
All refusals are collected before creating OUT; no evidence is written on refusal.

Writes only reads/book/{opus,astra,neon}.md (unchanged bytes), LAUNCH.toml,
LAUNCH.tsv (A-59's eight columns) and wholebook/I/MANIFEST.toml. The manifest
also names A-69's gate family/file and pins the generated LAUNCH.toml receipt.
X09's loadGateReports and A-59's loadLaunches read these forms. The collector records
inputs; X09 still judges the scores, rubric authority, policy and gaps.
-/

namespace V1.WholebookCollect
open V1.Chain V1.Controls

private def roles : Array String := #["opus", "astra", "neon"]
private def words (s : String) : Array String :=
  (s.splitOn "\n").toArray.flatMap fun l =>
    ((l.replace "\t" " ").splitOn " ").toArray.filter (!·.isEmpty)

private def fieldValues (record key : String) : Array (Array String) :=
  ((record.splitOn "\n").toArray.map words).filterMap fun ws =>
    if ws[0]? == some key then some (ws.extract 1 ws.size) else none

private def field (record key : String) : String :=
  ((fieldValues record key)[0]?.getD #[])[0]?.getD ""

private def promptRows (text : String) : Array (String × String) :=
  ((text.splitOn "\n").toArray.filter (fun l => !(trimStr l).isEmpty)).map fun line =>
    let ws := words line
    if ws.size == 2 then (ws[0]!, ws[1]!) else ("", "")

private def recordedPrompts (record : String) : String := Id.run do
  let mut inside := false
  let mut out := ""
  for line in record.splitOn "\n" do
    if trimStr line == "prompts:" then inside := true
    else if inside then
      if line.startsWith " " || line.startsWith "\t" then out := out ++ line ++ "\n"
      else inside := false
  return out

/-- The shell launchers use %z; the evidence uses RFC 3339's colon in the offset. -/
private def rfcTime (s : String) : String :=
  if s.length == 24 then
    String.ofList (s.toList.take 22) ++ ":" ++ String.ofList (s.toList.drop 22)
  else s

private def start? (role text : String) : Option (String × String × String) := do
  let ws := words ((text.splitOn "\n").headD "")
  let i := if role == "astra" then 1 else 2
  if role != "astra" then
    let tag ← ws[1]?
    if !tag.startsWith "[" || !tag.endsWith "]" || tag.length ≤ 2 ||
        !(tag.toList.drop 1 |>.dropLast).all isHexLower then none else pure ()
  if ws[i]? != some "start" || ws[i+2]? != some "model" then none else pure ()
  let job ← ws[i+1]?
  let model ← ws[i+3]?
  if !A76.canonicalId job || model.isEmpty then none else pure ()
  if role == "astra" then
    -- vm_proof.sh writes `on <the machine's name>`; `words` never yields an empty word.
    if ws[i+4]? != some "on" || (ws[i+5]?).isNone then none else pure ()
  else
    let j := if ws[i+4]? == some "effort" then i+6 else i+4
    let limit ← ws[j+1]?
    if ws[j]? != some "limit" || !limit.endsWith "s" ||
        ((limit.dropEnd 1).toString.toNat?).isNone then none else pure ()
  let time := rfcTime (← ws[0]?)
  if (parseRfc3339 time).isNone then none else some (time, job, model)

private def readText (p : System.FilePath) : IO String := do
  match ← X09.readStrict (p.parent.getD ".") (p.fileName.getD "") p.toString with
  | .ok t => return t
  | .error _ => return ""

structure Options where
  folder : System.FilePath
  results : System.FilePath
  readSet : System.FilePath
  policy : System.FilePath
  out : System.FilePath
  resumed : Array (String × System.FilePath) := #[]

private structure Collected where
  role : String
  claimedRole : Option String
  text : String
  time : String
  job : String
  model : String
  promptSha : String

private def prepare (o : Options) : IO (Array (String × String) × Array Collected × String × String × String × String) := do
  let mut errors : Array (String × String) := #[]
  let mut reports : Array Collected := #[]
  if (← o.out.pathExists) || (← isSymlinkPath o.out) then
    errors := errors.push ("out_exists", "output already exists")
  for (role, _) in o.resumed do
    if !(roles.contains role) || (o.resumed.filter (·.1 == role)).size > 1 then
      errors := errors.push ("resume:" ++ role, "only one chosen answer for each of Opus, Astra and Neon is allowed")
  let record ← readText (o.folder / "READ-RECORD.txt")
  if containsSub record "PREVIEW" || containsSub record.toLower "not counted" then
    errors := errors.push ("preview", "this read set is not counted")
  let tree := field record "read_sha256"
  let rubric := field record "rubric"
  if !isHexLower64 tree || !isHexLower64 rubric || !isHexLower64 (field record "read_manifest") ||
      (field record "source_commit").length != 40 || !(field record "source_commit").toList.all isHexLower ||
      (#["source_commit", "read_sha256", "read_manifest", "rubric", "models"].any fun k => (fieldValues record k).size != 1) then
    errors := errors.push ("record", "missing, duplicate or malformed READ-RECORD fields")
  let models := (fieldValues record "models").flatMap id
  let ps ← readText (o.folder / "prompts.sha256")
  let listed := promptRows ps
  let recorded := promptRows (recordedPrompts record)
  let setText ← readText o.readSet
  let policyText ← readText o.policy
  if setText.isEmpty then errors := errors.push ("read_set", "missing or unreadable read-set file")
  if policyText.isEmpty || (parseTomlStr policyText).toOption.isNone then
    errors := errors.push ("read_copy_policy", "missing or malformed read-copy policy")
  let pin := Base.Sha256.digest policyText.toUTF8
  for role in roles do
    let assignments := models.filter (·.startsWith (role ++ "="))
    let model := String.ofList ((assignments[0]?.getD "").toList.drop (role.length + 1))
    let rows := listed.filter (·.2 == "PROMPT-" ++ role ++ ".md")
    let recRows := recorded.filter (·.2 == "PROMPT-" ++ role ++ ".md")
    if assignments.size > 1 || rows.size > 1 || recRows.size > 1 then
      errors := errors.push ("duplicate:" ++ role, "role occurs more than once in the read folder records")
    let prompt ← readText (o.folder / role / "PROMPT.md")
    let original := o.results / role / "task/ANSWER.md"
    let answer := (o.resumed.find? (·.1 == role)).map (·.2) |>.getD original
    if prompt.isEmpty || !(← isRegularFile answer) || (← isSymlinkPath answer) || assignments.isEmpty then
      errors := errors.push ("absent:" ++ role, "role prompt, model or answer is missing")
    let promptSha := Base.Sha256.digest prompt.toUTF8
    if listed != recorded || rows != recRows || rows.size != 1 || rows[0]?.map (·.1) != some promptSha ||
        listed.size != 3 || recorded.size != 3 then
      errors := errors.push ("prompt:" ++ role, "prompt bytes or the two digest lists differ")
    let text ← readText answer
    let report := (parseReaderText text answer.toString).toOption.getD default
    if X09.bool? report.document "complete" != some true then
      errors := errors.push ("incomplete:" ++ role, "final JSON must say complete: true (a boolean)")
    if valFieldStr? report.document "kind" != some "gate" then
      errors := errors.push ("kind:" ++ role, "final JSON must say kind: gate")
    if valFieldStr? report.document "read_copy_policy_sha256" != some pin then
      errors := errors.push ("policy:" ++ role, "final JSON must bind the read-copy policy's sha256")
    if (valField? report.document "sample").isSome then
      errors := errors.push ("sampled:" ++ role, "final JSON contains sample")
    if report.scope? != some "book:I" then errors := errors.push ("scope:" ++ role, "scope must be book:I")
    if report.family? != some role || report.role? != some role then
      errors := errors.push ("family:" ++ role, "family and role must equal the folder role")
    if model.isEmpty || report.model? != some model then errors := errors.push ("model:" ++ role, "model differs from READ-RECORD")
    if report.treeSha != some tree then errors := errors.push ("tree:" ++ role, "tree differs from READ-RECORD")
    let logPath := o.results / role / (if role == "astra" then "LAUNCH.log" else "out/LAUNCH.log")
    let start := start? role (← readText logPath)
    if start.isNone then errors := errors.push ("start:" ++ role, "missing or malformed original start record")
    let (time, job, launchModel) := start.getD ("", "", "")
    if start.isSome && launchModel != model then errors := errors.push ("model:" ++ role, "start record model differs from READ-RECORD")
    reports := reports.push { role, claimedRole := report.role?, text, time, job, model, promptSha }
  for role in roles do
    if (reports.filter (·.claimedRole == some role)).size > 1 then
      errors := errors.push ("duplicate:" ++ role, "multiple results claim this role")
  for r in reports do
    if !r.job.isEmpty && (reports.filter (·.job == r.job)).size > 1 then
      errors := errors.push ("start:" ++ r.role, "launch jobs must be distinct")
  return (errors, reports, rubric, tree, pin, Base.Sha256.digest setText.toUTF8)

def collect (o : Options) : IO UInt32 := do
  let (errors, reports, rubric, tree, pin, setSha) ← prepare o
  if !errors.isEmpty then
    let mut seen : Array String := #[]
    for (key, why) in errors do
      if !seen.contains key then IO.println s!"REFUSED {key}: {why}"
      seen := seen.push key
    return Outcome.fail.exitCode
  -- Everything is validated before the first write, including a second existence check.
  if (← o.out.pathExists) || (← isSymlinkPath o.out) then
    IO.println "REFUSED out_exists: output already exists"
    return Outcome.fail.exitCode
  let mut launches := ""
  let mut manifest := ""
  let mut tsv := "reader\tjob\trole\tgate\tlaunched_at\ttree_sha256\tread_set_digest\tread_copy_policy_sha256\n"
  let kv := fun k v => k ++ " = " ++ tomlStr v ++ "\n"
  for r in reports do
    let path := "reads/book/" ++ r.role ++ ".md"
    let shared := kv "report" path ++ kv "file" path ++ kv "family" r.role ++ kv "kind" "gate" ++
      kv "role" r.role ++ kv "model" r.model ++ kv "started_at" r.time ++
      kv "rubric_sha256" rubric ++ kv "prompt_sha256" r.promptSha ++ kv "report_sha256" (Base.Sha256.digest r.text.toUTF8)
    launches := launches ++ "[[launch]]\n" ++ kv "gate" "yes" ++ kv "job" r.job ++ kv "read_copy_policy_sha256" pin ++ shared
    manifest := manifest ++ "[[reader]]\n" ++ shared
    tsv := tsv ++ s!"{r.role}\t{r.job}\t{r.role}\tyes\t{r.time}\t{tree}\t{setSha}\t{pin}\n"
  -- One generated launch receipt serves all three gate rows, with no extra output file.
  let receipt := "reads/book/LAUNCH.toml@" ++ Base.Sha256.digest launches.toUTF8
  manifest := manifest.replace "[[reader]]\n" ("[[reader]]\n" ++ kv "receipt" receipt)
  IO.FS.createDirAll (o.out / "reads/book")
  IO.FS.createDirAll (o.out / "wholebook/I")
  for r in reports do IO.FS.writeBinFile (o.out / "reads/book" / (r.role ++ ".md")) r.text.toUTF8
  IO.FS.writeFile (o.out / "reads/book/LAUNCH.toml") launches
  IO.FS.writeFile (o.out / "reads/book/LAUNCH.tsv") tsv
  IO.FS.writeFile (o.out / "wholebook/I/MANIFEST.toml") manifest
  return ← printSummary "wholebook collect" .pass "three counted reports collected"

def run (args : List String) : IO UInt32 := do
  let usage := "usage: v1 wholebook collect FOLDER RESULTS --read-set FILE --read-copy-policy FILE --out OUT [--resumed ROLE=PATH]..."
  let "collect" :: folder :: results :: rest := args | return ← printSummary "wholebook" .badInput usage
  let mut readSet : Option System.FilePath := none
  let mut policy : Option System.FilePath := none
  let mut out : Option System.FilePath := none
  let mut resumed := #[]
  let mut todo := rest
  while !todo.isEmpty do
    match todo with
    | "--read-set" :: p :: rs =>
      if readSet.isSome then return ← printSummary "wholebook" .badInput usage
      readSet := some p; todo := rs
    | "--read-copy-policy" :: p :: rs =>
      if policy.isSome then return ← printSummary "wholebook" .badInput usage
      policy := some p; todo := rs
    | "--out" :: p :: rs =>
      if out.isSome then return ← printSummary "wholebook" .badInput usage
      out := some p; todo := rs
    | "--resumed" :: p :: rs =>
      let role := (p.splitOn "=").headD ""
      let path := String.ofList (p.toList.drop (role.length + 1))
      if path.isEmpty then
        IO.println s!"REFUSED resume:{role}: expected ROLE=PATH"
        return Outcome.fail.exitCode
      resumed := resumed.push (role, System.FilePath.mk path); todo := rs
    | _ => return ← printSummary "wholebook" .badInput usage
  let (some setPath, some policyPath, some outPath) := (readSet, policy, out)
    | return ← printSummary "wholebook" .badInput usage
  collect { folder, results, readSet := setPath, policy := policyPath, out := outPath, resumed }

end V1.WholebookCollect
