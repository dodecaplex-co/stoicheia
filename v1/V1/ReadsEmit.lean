import V1.Reads
-- bz begin
import V1.Chain.Inputs
-- bz end

namespace V1
/-- GF-10 proposal (not landed): write each Book I unit's read set R(u) at cut time, with the same
    `computeUnitManifest` the check uses, so a read is bound to the bytes it was given. Writes
    `READS/read-sets/<u>.txt` (`digest  key`, sorted by UTF-8 key) and `READS/UNITS.tsv` with both verdict
    columns `pending`. Refuses to overwrite, and refuses any `<external>` key: the Heath store (a lock) and the
    gate rubric must both be given, so every key is bound. -/
def emitReadSets (tree readsDir : System.FilePath)
    (heathOpt? : Option System.FilePath := none)
    (gateOpt? : Option System.FilePath := none)
    -- bz begin
    (workDir? : Option System.FilePath := none)
    (normalization : Array Exclusion := semanticPageProjects) : IO (Outcome × String) := do
    -- bz end
  if !(← isPathDir tree) then return (.badInput, s!"not a directory: {tree}")
  let hasLake := (← isRegularFile (tree / "lakefile.toml")) || (← isRegularFile (tree / "lakefile.lean"))
  if !hasLake || !(← isRegularFile (tree / "Certificate/Facts.lean")) then
    return (.badInput, s!"missing lakefile or Certificate/Facts.lean in {tree}")
  let outputExists ← try
    let _ ← (readsDir / "read-sets").symlinkMetadata
    pure true
  catch _ => try
    let _ ← (readsDir / "UNITS.tsv").symlinkMetadata
    pure true
  catch _ => pure false
  if outputExists then
    return (.badInput, s!"refusing to overwrite: {readsDir} already holds read-sets/ or UNITS.tsv")
  let units ← match ← loadBookIUnits tree false with | .ok us => pure us | .error e => return (.badInput, e)
  let heathSrc ← match ← loadHeathSource tree heathOpt? with | .ok s => pure s | .error e => return (.badInput, e)
  let gateHash? ← match ← resolveGateRubric tree gateOpt? true with | .ok h => pure h | .error e => return (.badInput, e)
  match gateHash? with
  | some h => if h == "absent" then return (.badInput, "gate rubric has no <!-- PROMPT BODY --> line")
  | none => return (.badInput, "emit needs the gate rubric (--gate FILE)")
  let work ← match workDir? with | some d => pure d | none => defaultWorkDir tree
  if ← workOverlapsTree tree work then
    return (.badInput, s!"work directory overlaps source tree: {work}")
  if ← pathsOverlapOrSame readsDir work then
    return (.badInput, s!"read output directory overlaps work directory: {readsDir}")
  let (factsJson, graphJson) ← match ← loadFactsAndGraph tree work with
    | .ok p => pure p
    | .error e =>
      if e.startsWith "timeout:build:" then return (.timeout "build", e)
      if e.startsWith "timeout:facts:" then return (.timeout "facts", e)
      if e.startsWith "timeout:env_audit:" then return (.timeout "env_audit", e)
      return (.fail, e)
  let gMap ← match parseGraphMap graphJson with | .ok g => pure g | .error e => return (.badInput, e)
  if gMap.isEmpty then return (.badInput, "declaration graph has no Elements declarations")
  for row in (valList? graphJson).getD #[] do
    for field in #["name", "kind", "module"] do
      if (trimStr ((valFieldStr? row field).getD "")).isEmpty then
        return (.badInput, s!"declaration graph has a missing or empty {field}")
    for field in #["type_uses", "value_uses"] do
      let some xs := valField? row field >>= valList?
        | return (.badInput, s!"declaration graph has a malformed {field}")
      if xs.any (fun v => (valStr? v).isNone) then
        return (.badInput, s!"declaration graph has a non-string {field} entry")
  let some propArr := valField? factsJson "propositions" >>= valList?
    | return (.badInput, "facts.json missing propositions array")
  if propArr.isEmpty then return (.badInput, "facts.json has an empty propositions array")
  let mut byRef : Std.HashMap String Base.Value := {}
  let mut byName : Std.HashMap String String := {}
  for entry in propArr do
    let some ref := valFieldStr? entry "ref" | return (.badInput, "facts.json entry missing ref")
    let some nm := valFieldStr? entry "name" | return (.badInput, "facts.json entry missing name")
    if (trimStr ref).isEmpty || (trimStr nm).isEmpty then
      return (.badInput, "facts.json entry has an empty ref or name")
    if byRef.contains ref then return (.badInput, s!"facts.json duplicate ref {ref}")
    byRef := byRef.insert ref entry
    byName := byName.insert ("Elements." ++ nm) ref
  for u in units do
    let some ent := byRef[u.short]? | return (.badInput, s!"facts.json missing unit {u.short}")
    if (valFieldStr? ent "name") != some s!"BookI.Prop{u.num}" then
      return (.badInput, s!"facts.json has the wrong name for {u.short}")
    if !gMap.contains s!"Elements.BookI.Prop{u.num}" then
      return (.badInput, s!"declaration graph missing {u.short}")
  let ovRows ← parseOverlapRows tree
  let termsDoc ← if ← isRegularFile (tree / "review/terms.toml") then
      match ← readUtf8File (tree / "review/terms.toml") with
      | .ok s => match parseTomlStr s with
        | .ok d => pure (some d)
        | .error e => return (.badInput, s!"review/terms.toml: {e}")
      | .error _ => return (.badInput, "cannot read review/terms.toml")
    else pure none
  let maxProp := units.size
  let mut rendered : Array (String × String) := #[]
  -- bz begin
  let mut used : Array (String × String) := #[]
  -- bz end
  let mut absentKeys := 0
  for u in units do
    -- bz begin
    let (computed, unitExt) ← match ← computeUnitManifest tree u maxProp byRef byName gMap ovRows termsDoc heathSrc gateHash? normalization with
    -- bz end
      | .ok p => pure p
      | .error e => return (.badInput, e)
    if !unitExt.isEmpty then
      return (.badInput, s!"{u.short}: unbound keys ({String.intercalate ", " (sortStrs unitExt.toArray).toList}); give --heath LOCK")
    let entries := (computed.fold (fun acc k v => acc.push (k, v)) (#[] : Array (String × String))).qsort
      (fun a b => bytesLT a.1.toUTF8 b.1.toUTF8)
    for (k, v) in entries do
      if v == "absent" && (k.startsWith "heath:" || k.startsWith "scan:") then
        return (.badInput, s!"{u.short}: missing bound source key {k}")
      if v == "absent" then absentKeys := absentKeys + 1
    rendered := rendered.push (u.short, String.join (entries.toList.map fun (k, v) => s!"{v}  {k}\n"))
    -- bz begin
    match ← leanUsedText tree u computed gMap with
    | .error e => return (.badInput, e)
    | .ok s => used := used.push (u.short, s)
    -- bz end
  IO.FS.createDirAll (readsDir / "read-sets")
  let mut tsv := "unit\tread_set_digest\tclaude\tastra\n"
  for (short, txt) in rendered do
    IO.FS.writeFile (readsDir / s!"read-sets/{short}.txt") txt
    tsv := tsv ++ s!"{short}\t{Base.Sha256.digest txt.toUTF8}\tpending\tpending\n"
  IO.FS.writeFile (readsDir / "UNITS.tsv") tsv
  -- bz begin
  IO.FS.createDirAll (readsDir / "used")
  for (short, text) in used do IO.FS.writeFile (readsDir / s!"used/{short}.txt") text
  let audit ← match ← sharedLeanReadSet tree units heathSrc gateHash? with
    | .error e => return (.badInput, e)
    | .ok m => pure m
  IO.FS.createDirAll (readsDir / "bookzero")
  IO.FS.writeFile (readsDir / "bookzero/READ-SET.txt") (renderReadSet audit)
  -- bz end
  let treeHash ← match ← treeSha256 tree with
    | .ok h => pure (String.ofList (h.toList.take 12))
    | .error e => return (.badInput, e)
  return (.pass, s!"tree={treeHash}; emitted read sets: units={units.size}; absent_keys={absentKeys}")

/-- Keep the existing read checker intact; emit uses its same input resolver. -/
def runReadsWithEmit (args : List String) : IO UInt32 := do
  -- bz begin
  -- Resolve policy through the chain's trusted outside-input resolver for both CLI modes.
  let mut policy? : Option System.FilePath := none
  let mut filtered : List String := []
  let mut scan := args
  while !scan.isEmpty do
    match scan with
    | "--policy" :: p :: xs => policy? := some p; scan := xs
    | x :: xs => filtered := filtered ++ [x]; scan := xs
    | [] => break
  let mut positional := filtered
  while !positional.isEmpty do
    match positional with
    | "--heath" :: _ :: xs | "--gate" :: _ :: xs | "--work" :: _ :: xs => positional := xs
    | "--emit" :: xs | "--quiet" :: xs => positional := xs
    | _ => break
  let some tree := positional.head?
    | return ← printSummary "reads" .badInput "missing TREE"
  let outside ← match ← Chain.resolveOutsideInputs tree { policy? } with
    | .error e => return ← printSummary "reads" .badInput e
    | .ok o => pure o
  let mut normalization := semanticPageProjects
  if let some p := outside.policy? then
    let need ← if policy?.isSome then pure true else isRegularFile (p / "NORMALIZATION.toml")
    if need then
      match ← loadNormalization p with
        | .error e => return ← printSummary "reads" .badInput s!"policy/NORMALIZATION.toml: {e}"
        | .ok es => normalization := es
  let args := filtered
  if !args.contains "--emit" then return ← runReads args normalization
  -- bz end
  let mut pos : Array System.FilePath := #[]
  let mut heath? : Option System.FilePath := none
  let mut gate? : Option System.FilePath := none
  let mut work? : Option System.FilePath := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--heath" :: d :: xs => heath? := some d; rest := xs
    | "--gate" :: f :: xs => gate? := some f; rest := xs
    | "--work" :: d :: xs => work? := some d; rest := xs
    | "--quiet" :: xs | "--emit" :: xs => rest := xs
    | a :: xs =>
      if a.startsWith "-" then return ← printSummary "reads" .badInput s!"unknown option: {a}"
      pos := pos.push a
      rest := xs
    | [] => break
  if pos.size != 2 then
    return ← printSummary "reads" .badInput "usage: v1 reads TREE READS [--heath DIR] [--gate FILE] [--work DIR] [--quiet] [--emit]"
  -- bz begin
  let (o, detail) ← emitReadSets pos[0]! pos[1]! heath? gate? work? normalization
  -- bz end
  printSummary "reads" o detail
 

end V1
