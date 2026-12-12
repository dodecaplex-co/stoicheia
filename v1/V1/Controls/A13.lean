import V1.Controls.Core
import V1.Controls.Adapt

namespace V1.Controls.A13
open V1 V1.Chain V1.Controls

/-! ## Core -/

-- Batch-local helpers shared by A-36, A-39, A-69 and X06; integration candidates in NOTES.md.
def norm (s : String) : String := Fidelity.norm s
def canonical (s : String) : Bool := !s.isEmpty && !(System.FilePath.mk s).isAbsolute && !s.contains '\\' &&
  (s.splitOn "/").all (fun p => !p.isEmpty && p != "." && p != "..")
-- Serialize a file path losslessly as one finding anchor (including root dotfiles and ':' in names).
-- This qualifies/escapes the actual path; it never hashes a finding key or substitutes a fallback identity.
def pathAnchor (rel : String) : String := Id.run do
  let hex := "0123456789ABCDEF".toList.toArray
  let mut escaped := ""
  for c in rel.toList do
    if c.isWhitespace || c == ':' || c == '%' then
      for b in (String.singleton c).toUTF8.data do
        escaped := escaped ++ "%" ++ String.singleton hex[b.toNat / 16]! ++ String.singleton hex[b.toNat % 16]!
    else escaped := escaped.push c
  return if escaped.contains '/' || (escaped.contains '.' && (anchorForm? escaped).isSome) then escaped else "./" ++ escaped

-- Bare lower-case or quoted Lean names get a content hash of that name itself (C12).
-- Ordinary qualified names retain their exact spelling.
def declAnchor (name : String) : String :=
  let first := name.toList.headD '_' 
  if 'A' ≤ first && first ≤ 'Z' && name.toList.all (fun c => c.isAlphanum || c == '_' || c == '.') then name
  else hashAnchor name

def readAt (root : System.FilePath) (rel anchor : String) (whitespaceEmpty : Bool := true) : IO (Except Finding String) := do
  if !canonical rel then return .error (inputMalformed anchor "noncanonical input path")
  try
    -- The root may be reached through an alias (`/tmp`, `/var`, a linked home): the frozen resolver accepts it and
    -- digests its real path, so the reader starts from the same real path. A symlink or special file at any
    -- component below the root stays `input_unreadable`.
    let realRoot ← IO.FS.realPath root
    let mut p := realRoot
    if (← p.symlinkMetadata).type != .dir then return .error (inputUnreadable anchor "nonregular input root")
    for part in rel.splitOn "/" do
      p := p / part
      let md ← try pure (some (← p.symlinkMetadata)) catch e =>
        match e with
        | .noFileOrDirectory .. => pure none
        | _ => throw e
      let some md := md | return .error (inputMissing anchor s!"missing {anchor}")
      if md.type == .symlink || md.type == .other || (p != realRoot / rel && md.type != .dir) then
        return .error (inputUnreadable anchor s!"nonregular {anchor}")
    if !(← isRegularFile p) then return .error (inputUnreadable anchor s!"nonregular {anchor}")
    match ← readUtf8File p with
    | .error _ => return .error (inputUnreadable anchor s!"cannot read UTF-8 {anchor}")
    | .ok txt =>
      if txt.isEmpty || (whitespaceEmpty && (trimStr txt).isEmpty) then return .error (inputEmpty anchor s!"empty {anchor}")
      return .ok txt
  catch _ => return .error (inputUnreadable anchor s!"cannot read {anchor}")
def readTree (inp : CoreIn) (rel : String) : IO (Except Finding String) := readAt inp.tree rel (pathAnchor rel)
def readOutside (root? : Option System.FilePath) (flag logicalRoot rel : String) : IO (Except Finding String) := do
  let some root := root? | return .error (inputMissing flag s!"missing {flag}")
  readAt root rel (pathAnchor (logicalRoot ++ "/" ++ rel)) false
def toml (anchor txt : String) : Except Finding Base.Value :=
  (parseTomlStr txt).mapError (fun _ => inputMalformed anchor s!"malformed TOML {anchor}")
def json (anchor txt : String) : Except Finding Base.Value :=
  (parseJsonStr txt).mapError (fun _ => inputMalformed anchor s!"malformed JSON {anchor}")
def str (anchor : String) (v : Base.Value) (k : String) : Except Finding String := do
  let some s := valFieldStr? v k | throw (inputMalformed anchor s!"missing string {k}")
  if s.isEmpty then throw (inputMalformed anchor s!"empty string {k}")
  return s

def arr (anchor : String) (v : Base.Value) (k : String) : Except Finding (Array Base.Value) :=
  match valField? v k >>= valList? with
  | some xs => .ok xs
  | none => .error (inputMalformed anchor s!"missing array {k}")
def strings (anchor : String) (v : Base.Value) (k : String) : Except Finding (Array String) := do
  let xs ← arr anchor v k
  xs.mapM fun x => match valStr? x with
    | some s => if s.isEmpty then .error (inputMalformed anchor s!"empty member of {k}") else .ok s
    | none => .error (inputMalformed anchor s!"nonstring member of {k}")
def onlyKeys (anchor : String) (v : Base.Value) (ks : Array String) : Except Finding Unit := do
  let some fields := valDict? v | throw (inputMalformed anchor "expected table")
  if fields.any (fun (k, _) => !ks.contains k) then throw (inputMalformed anchor "unknown field")
def unique (xs : Array String) : Bool := xs.toList.eraseDups.length == xs.size

def finding (cause : String) (anchors : List String := []) (msg : String := "") : Finding :=
  { key := mkKey cause anchors, msg := if msg.isEmpty then cause else msg }
def red (f : Finding) : CoreOut := CoreOut.ofFindings #[f]

-- Marked disclosures shared with A-39. Reject stray/unclosed closing markers.
def findMarkedPassages (text marker : String) : Except String (Array String) := do
  let kind := (marker.splitOn ":").headD marker
  let openPrefix := " " ++ kind ++ ":"
  let plainOpen := " " ++ kind ++ " "
  let selectedOpen := " " ++ marker ++ " "
  let closeToken := " /" ++ kind ++ " "
  let mut active := false
  let mut selected := false
  let mut body := ""
  let mut out := #[]
  for chunk in (text.splitOn "<!--").drop 1 do
    let parts := chunk.splitOn "-->"
    if parts.length < 2 then
      if active || chunk.startsWith openPrefix then throw "unclosed marker"
      continue
    let token := parts.headD ""
    let following := String.intercalate "-->" parts.tail
    let isOpen := token == plainOpen || (token.startsWith openPrefix && token.endsWith " ")
    if isOpen then
      if active then throw "nested marker"
      active := true
      selected := token == selectedOpen
      body := ""
    else if token == closeToken then
      if !active then throw "stray closing marker"
      if selected then out := out.push body
      active := false
      selected := false
      body := ""
    else if selected then
      body := body ++ "<!--" ++ token ++ "-->"
    if selected then body := body ++ following
  if active then throw "unclosed marker"
  return out

structure Claim where
  file : String
  mode : String
  audit : String
  paragraph : String
  deriving Inhabited

def looksClaim (s : String) : Bool :=
  let low := s.toLower
  (containsSub low "postulate 2" || containsSub low "postulate2") &&
  #["follows from", "derivable", "be derived", "derived from", "redundant", "is a theorem", "provable"].any (containsSub low)

/-- review b10 A-13-F2: a paragraph ends at a blank line, and a line of only spaces or tabs is blank (CommonMark), so
    such a line never joins an unmarked claim to the marked note above it. Each paragraph is its non-blank lines. -/
private def splitParagraphs (txt : String) : Array (List String) := Id.run do
  let mut paras : Array (List String) := #[]
  let mut cur : Array String := #[]
  for line in (txt.replace "\r\n" "\n").splitOn "\n" do
    if (trimStr line).isEmpty then
      if !cur.isEmpty then paras := paras.push cur.toList; cur := #[]
    else cur := cur.push line
  if !cur.isEmpty then paras := paras.push cur.toList
  return paras

/-- review b10 A-13-F2: a sentence ends at `. `, `? ` or `! ` (whitespace normalised). A `;` joins two clauses of one
    sentence, and a claim may run across it ("Postulate 2 is no axiom here; it is derivable"), so it splits nothing.
    A sentence that holds no `? ` or `! ` is the text the `. ` split always gave, so its key's hash is unchanged. -/
private def splitSentences (text : String) : List String :=
  ((norm text).splitOn ". ").flatMap fun s => (s.splitOn "? ").flatMap (·.splitOn "! ")

def scanClaims (file txt : String) : Array Claim × Array Finding := Id.run do
  let paragraphs := splitParagraphs txt
  let mut claims := #[]
  let mut fs := #[]
  for lines in paragraphs do
    let markers := lines.filter (containsSub · "<!-- claim:postulate2-derivable:")
    if markers.isEmpty then
      for sentence in splitSentences (String.intercalate "\n" lines) do
        if looksClaim sentence then fs := fs.push (finding "unmarked_claim" [pathAnchor file, hashAnchor (norm sentence)])
    else
      let marker := trimStr (markers.headD "")
      let body := norm (String.intercalate "\n" (lines.filter (fun l => !markers.contains l)))
      if markers.length != 1 || trimStr (lines.headD "") != marker || body.isEmpty then
        fs := fs.push (finding "marker_malformed" [pathAnchor file])
      else if marker == "<!-- claim:postulate2-derivable:earlier-set -->" then
        claims := claims.push { file, mode := "earlier-set", audit := "", paragraph := body }
        if !(containsSub body.toLower "earlier set" || containsSub body.toLower "set of 48") then
          fs := fs.push (finding "earlier_set_unlabelled" [pathAnchor file])
      else if marker.startsWith "<!-- claim:postulate2-derivable:current audit=" && marker.endsWith " -->" then
        let name := String.ofList ((marker.toList.drop "<!-- claim:postulate2-derivable:current audit=".length).dropLast.dropLast.dropLast.dropLast)
        if name.isEmpty || !(name.splitOn ".").all (fun s => !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_')) then
          fs := fs.push (finding "marker_malformed" [pathAnchor file])
        else claims := claims.push { file, mode := "current", audit := name, paragraph := body }
      else fs := fs.push (finding "marker_malformed" [pathAnchor file])
  if !unique (claims.map fun c => c.mode ++ ":" ++ c.audit) then fs := fs.push (finding "marker_malformed" [pathAnchor file])
  return (claims, fs)

structure Facts where
  work : System.FilePath
  auditBuilt : Bool
  auditTimedOut : Bool
  kernel : IO ChainKernelState

private def probeSource (names modules : Array String) (elementsAliases : Bool) : String :=
  "import Lean\n" ++ String.intercalate "\n" (modules.toList.map ("import " ++ ·)) ++ "\nopen Lean Meta in\n#eval show MetaM Unit from do\n  let env ← getEnv\n  let mut rows := #[]\n  for s in (" ++
  (Lean.Json.arr (names.map Lean.Json.str)).compress.replace "[" "#[" ++ " : Array String) do\n" ++
  "    let n := (s.splitOn \".\").foldl Name.str Name.anonymous\n    let n := if env.contains n then n else " ++ (if elementsAliases then "((\"Elements.\" ++ s).splitOn \".\").foldl Name.str Name.anonymous" else "n") ++ "\n    match env.find? n with\n    | none => rows := rows.push (Json.mkObj [(\"name\", Json.str s), (\"exists\", Json.bool false)])\n    | some ci =>\n" ++
  "      let ty ← withOptions (fun o => o |>.setBool `pp.notation false |>.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true |>.setBool `pp.fieldNotation false |>.setBool `pp.structureInstances false |>.set `format.width (100000 : Nat)) do\n        pure ((← ppExpr ci.type).pretty 100000)\n" ++
  "      let axs ← collectAxioms n\n      rows := rows.push (Json.mkObj [(\"name\", Json.str s), (\"exists\", Json.bool true), (\"theorem\", Json.bool ci.isTheorem), (\"type\", Json.str ty), (\"axioms\", Json.arr (axs.map fun a => Json.str a.toString))])\n  IO.println (\"A13-FACT \" ++ (Json.arr rows).compress)\n"

-- Shared staged environment probe for the two Lean routes. The work copy comes from the engine.
def probeDeclarations (inp : CoreIn) (work : System.FilePath) (workName : String)
    (modules names : Array String) (elementsAliases : Bool := false) : IO (Except CoreOut (Array Base.Value)) := do
  let dir := work / ".control-work" / workName
  let failed := red (finding "probe_unavailable" ["probe"] "environment probe unavailable")
  if modules.isEmpty || modules.any (fun m => !(m.splitOn ".").all (fun s => !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_'))) then return .error failed
  if ← pathsOverlapOrSame inp.tree dir then return .error (red (inputUnreadable "--work" "probe workspace overlaps tree"))
  try
    removePathRec dir
    IO.FS.createDirAll dir
    let src ← IO.FS.realPath dir
    IO.FS.writeFile (src / "Probe.lean") (probeSource names modules elementsAliases)
    let limit ← resolveStepTimeoutMs "env_audit" inp.timeoutMs? inp.stepTimeouts
    let res ← runProcTimed (← resolveTool "lake") #["env", "lean", (src / "Probe.lean").toString] (some work) (← cleanToolEnv) (some limit)
    removePathRec dir
    if res.timedOut then return .error (CoreOut.ofTimeout "env_audit" "environment probe timed out")
    if res.exitCode != 0 then return .error failed
    let rows := (res.stdout.splitOn "\n").filter (·.startsWith "A13-FACT ")
    if rows.length != 1 then return .error failed
    let parsed := parseJsonStr (String.ofList ((rows.headD "").toList.drop 9))
    let some vals := parsed.toOption >>= valList? | return .error failed
    if vals.size != names.size || !unique (vals.filterMap (valFieldStr? · "name")) ||
        names.any (fun n => !vals.any (fun v => valFieldStr? v "name" == some n)) then return .error failed
    return .ok vals
  catch _ =>
    removePathRec dir
    return .error failed

def core (inp : CoreIn) (f : Facts) : IO CoreOut := do
  let mut claims : Array Claim := #[]
  let mut fs : Array Finding := #[]
  for rel in #["AXIOMS.md", "docs/FORMALIZATION.md", "README.md"] do
    match ← readTree inp rel with
    | .error e => fs := fs.push e
    | .ok txt =>
      let (cs, errs) := scanClaims rel txt
      claims := claims ++ cs; fs := fs ++ errs
  let lock ← match ← readTree inp "Certificate/axioms.lock" with
    | .error e => return red e
    | .ok txt => match toml "Certificate/axioms.lock" txt with
      | .error e => return red e
      | .ok v => pure v
  let some axes := valField? lock "axioms" >>= valDict? | return red (inputMalformed "Certificate/axioms.lock" "missing axioms")
  if axes.any (fun (n, v) => n.isEmpty || (valStr? v).isNone || (norm ((valStr? v).getD "")).isEmpty) then
    return red (inputMalformed "Certificate/axioms.lock" "invalid locked axiom statement")
  let some statement := (axes.find? (·.1 == "Postulate2")).bind (valStr? ∘ Prod.snd)
    | return red (finding "postulate2_absent" ["Certificate/axioms.lock"])
  let current := claims.filter (·.mode == "current")
  if current.isEmpty then return CoreOut.ofFindings fs
  for rel in #["Audit.lean", "Audit/Postulate2.lean"] do
    if let .error e ← readTree inp rel then fs := fs.push e
  if !fs.isEmpty then return CoreOut.ofFindings fs
  if f.auditTimedOut then return CoreOut.ofTimeout "build" "audit build timed out"
  if !f.auditBuilt then return CoreOut.ofFindings (current.map fun c => finding "kernel_fail" [declAnchor c.audit])
  let ks ← f.kernel
  let mut kernelTimeouts : CoreOut := {}
  if ks.outcomes.isEmpty then return red (finding "probe_unavailable" ["probe"] "kernel step returned no roots")
  let mut auditSeen := false
  let mut kernelFailed := false
  for (root, outcome) in ks.outcomes.toList.toArray.qsort (fun a b => a.1 < b.1) do
    if isAuditMod root then auditSeen := true
    match outcome with
    | .pass => pure ()
    | .fail _ => kernelFailed := true
    | .timeout step msg => kernelTimeouts := kernelTimeouts ++ CoreOut.ofTimeout step msg
  if !auditSeen || kernelFailed then fs := fs ++ current.map (fun c => finding "kernel_fail" [declAnchor c.audit])
  if !fs.isEmpty || !kernelTimeouts.timeouts.isEmpty then return CoreOut.ofFindings fs ++ kernelTimeouts
  let vals ← match ← probeDeclarations inp f.work "A13" #["Audit"] (current.map (·.audit) |>.toList.eraseDups.toArray) with
    | .error out => return out
    | .ok vs => pure vs
  for c in current do
    let some v := vals.find? (fun v => valFieldStr? v "name" == some c.audit) | return red (finding "probe_unavailable" ["probe"])
    if valField? v "exists" != some (.bool true) then fs := fs.push (finding "audit_missing" [declAnchor c.audit]); continue
    if valField? v "theorem" != some (.bool true) then fs := fs.push (finding "audit_missing" [declAnchor c.audit]); continue
    if (valFieldStr? v "type").map norm != some (norm statement) then fs := fs.push (finding "conclusion_differs" [declAnchor c.audit])
    let some axs := valField? v "axioms" >>= valList? | return red (finding "probe_unavailable" ["probe"])
    for axv in axs do
      let some ax := valStr? axv | return red (finding "probe_unavailable" ["probe"])
      if ax == "sorryAx" then fs := fs.push (finding "sorry" [declAnchor c.audit])
      else if ax == "Elements.Postulate2" then fs := fs.push (finding "circular" [declAnchor c.audit])
      else if !axes.any (fun (k, _) => ax == (if k.startsWith "Elements." then k else "Elements." ++ k)) && !#["propext", "Classical.choice", "Quot.sound"].contains ax then
        fs := fs.push (finding "unadmitted" [declAnchor c.audit, declAnchor ax])
  return CoreOut.ofFindings fs
def control : Control := {
  id := "A-13", family := "axioms", scope := "book", control := "Postulate 2 derivability claims have noncircular kernel proofs",
  redWhen := "an unmarked, circular or unsupported current claim", upstream := "foundations, audit and public claims", release := "v1"
  edges := #[{ id := "postulate2_claim", fromPats := #["foundations", "overlaps", "public-docs"], toPat := "axioms-doc", check := "postulate2_claim", status := .built, order := 1200 }]
  routes := #[{ check := "postulate2_claim", clean := "testdata/chain/A-13/clean", plant := "testdata/chain/A-13/plant-circular", target := "axioms-doc", key := "circular:Audit.Postulate2.of_the_rest" }]
  plants := #[{ check := "postulate2_claim", fixture := "testdata/chain/A-13/plant-conclusion", target := "axioms-doc", key := "conclusion_differs:Audit.Postulate2.of_the_rest" },
    { check := "postulate2_claim", fixture := "testdata/chain/A-13/plant-sorry", target := "axioms-doc", key := "sorry:Audit.Postulate2.of_the_rest" },
    { check := "postulate2_claim", fixture := "testdata/chain/A-13/plant-unadmitted", target := "axioms-doc", key := "unadmitted:Audit.Postulate2.of_the_rest:Audit.Postulate2.unadmitted" },
    { check := "postulate2_claim", fixture := "testdata/chain/A-13/plant-audit-missing", target := "axioms-doc", key := "audit_missing:Audit.Postulate2.of_the_rest" },
    { check := "postulate2_claim", fixture := "testdata/chain/A-13/plant-unmarked", target := "axioms-doc", key := "unmarked_claim:AXIOMS.md:h933ffc328875" },
    { check := "postulate2_claim", fixture := "testdata/chain/A-13/plant-input-unreadable", target := "axioms-doc", key := "input_unreadable:README.md" },
    { check := "postulate2_claim", fixture := "testdata/chain/A-13/plant-input-missing", target := "axioms-doc", key := "input_missing:docs/FORMALIZATION.md" }]
  inputs := #["AXIOMS.md", "docs/FORMALIZATION.md", "README.md", "Certificate/axioms.lock", "Audit.lean", "Audit/Postulate2.lean"]
  causes := #["unmarked_claim", "marker_malformed", "earlier_set_unlabelled", "audit_missing", "conclusion_differs", "kernel_fail", "sorry", "circular", "unadmitted", "probe_unavailable", "postulate2_absent"]
}
end V1.Controls.A13

/-! ## Adapter -/
namespace V1.Controls.A13
private def facts (ctx : V1.Chain.ChainCtx) : Facts :=
  { work := ctx.work, auditBuilt := ctx.auditBuildOk, auditTimedOut := ctx.auditBuildTimedOut, kernel := V1.Chain.ensureKernelChecked ctx }
def checks : Array (String × V1.Chain.EdgeCheckFn) := #[("postulate2_claim", leanGlobalAdapter core facts)]
end V1.Controls.A13
