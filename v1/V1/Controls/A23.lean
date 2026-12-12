import V1.Controls.Core
import V1.Controls.Shared.BuildInputs
import V1.Controls.Adapt
import V1.Controls.Shared.TreeInputs
import V1.Agree

namespace V1.Controls.A23
open V1 V1.Chain V1.Controls

/-! ## Core -/

-- TWIN of A28.lean, A41.lean `safeKeys` (ADAPT E-d; MERGE-RULES M6: one shared place at the next interface change).
/-- A backstop: re-anchor only an offending segment (`hashAnchor`), never the whole key. -/
private def safeKeys (o : CoreOut) : CoreOut :=
  { o with findings := o.findings.map fun f =>
      if (keyLint f.key).isNone then f else
        match f.key.splitOn ":" with
        | cause :: anchors =>
          let fixA := fun (a : String) => if (anchorForm? a).isSome then a else hashAnchor a
          { key := mkKey (if isCauseName cause then cause else "input_malformed") (anchors.map fixA)
            msg := f.msg ++ s!" (anchor {f.key})" }
        | [] => f }

/-- One key anchor from a token or name: itself when it has an anchor form, else `hashAnchor` of it, before the key
    is joined (ADAPT E-d; a numeric token such as `0` or a name holding `:`). -/
private def tokAnchor (t : String) : String := if t.contains ':' || (anchorForm? t).isNone then hashAnchor t else t

-- TWIN of A23.lean, A28.lean, A38.lean `stageCopy` (review-b1 X-1; MERGE-RULES M6: `Shared/Work.lean` at the next
-- interface change). The judged tree's folders and regular files, never its build products (`.lake`) or repository
-- (`.git`), copied into a private folder outside it; a symlink or special file is not copied (the build then fails
-- closed). Nothing is written under the judged tree.
private partial def stageCopy (src dst : System.FilePath) (top : Bool := true) : IO Unit := do
  IO.FS.createDirAll dst
  for e in ← src.readDir do
    if top && (e.fileName == ".lake" || e.fileName == ".git") then continue
    let md ← e.path.symlinkMetadata
    match md.type with
    | .dir => stageCopy e.path (dst / e.fileName) false
    | .file => IO.FS.writeBinFile (dst / e.fileName) (← IO.FS.readBinFile e.path)
    | _ => pure ()

structure Facts where
  names : Array String := #[]
  refs : Array (Nat × String) := #[]
  ownUses : Array String := #[]
  entries : Array String := #[]
  companionsOk : Bool := true
  pm : PropDeclMeta := {}
  deriving Inhabited

private structure Run where
  textNorm : String
  lines : Array Nat
  deriving Inhabited

/-- Copy of the frozen dash-run segmentation: comments and strings do not become code. -/
private def runs (src : String) (base : Nat) : Except String (Array Run) := do
  let sc ← Fidelity.scan src
  let chars := Fidelity.chars src
  let mut dashSet : Std.HashSet Nat := {}
  for (i, j) in sc.comments do
    if (Fidelity.slice chars i j).startsWith "--" then dashSet := dashSet.insert (Fidelity.lineAt chars i - 1)
  let raw := (src.splitOn "\n").toArray
  let code := ((String.ofList sc.code.toList).splitOn "\n").toArray
  let mut out := #[]
  let mut comments : Array String := #[]
  let mut lns : Array Nat := #[]
  let mut block := false
  for idx in [:raw.size] do
    let t := trimStr raw[idx]!
    let hasCode := !(trimStr ((code[idx]?.getD "").replace "·" " ")).isEmpty
    if !hasCode && dashSet.contains idx && t.startsWith "--" then
      if !lns.isEmpty || block then
        if !comments.isEmpty then out := out.push { textNorm := Fidelity.norm (String.intercalate " " comments.toList), lines := lns }
        comments := #[]; lns := #[]
      comments := comments.push ((t.drop 2).toString |> trimStr)
      block := false
    else if hasCode then
      if !comments.isEmpty then lns := lns.push (base + idx)
    else if !t.isEmpty && t != "·" && !comments.isEmpty && lns.isEmpty then block := true
  if !comments.isEmpty then out := out.push { textNorm := Fidelity.norm (String.intercalate " " comments.toList), lines := lns }
  return out

/-- ADAPT A-23 item 2: the passage selector is `hashAnchor` of the normalised `at` text (was `s` + 8 hex). -/
private def selector (atText : String) : String :=
  hashAnchor (Fidelity.norm atText)
private def runFor (rs : Array Run) (atText : String) : Option Run :=
  let atNorm := Fidelity.norm atText
  let hits := rs.filter (fun r => !atNorm.isEmpty && containsSub r.textNorm atNorm)
  if hits.size == 1 then some hits[0]! else none
private def runUses (f : Facts) (r : Run) : Array String :=
  (f.refs.filter (fun (ln, _) => r.lines.contains ln)).map (·.2)
private def resolve (f : Facts) (ns : Array String) (token : String) : Array String :=
  ((#[token, "Elements." ++ token] ++ ns.map (· ++ "." ++ token)).foldl
    (fun acc n => if f.names.contains n && !acc.contains n then acc.push n else acc) #[])

/-- A23B (27 Nov 2026, round 3, Neon's): if `line` is a GFM pipe-table row (at most 3 leading spaces, starting with `|` and ending with
    an unescaped `|` before trailing spaces/tabs/`\r`), return its unescaped cell count; otherwise `none`. -/
private def pipeCells? (line : String) : Option Nat := Id.run do
  -- A CR is allowed only at the end of a CRLF line, never inside a Markdown row.
  if (line.dropEnd 1).toString.contains '\r' then return none
  let cs := line.toList.toArray
  let mut i := 0
  while i < cs.size && cs[i]! == ' ' && i < 4 do i := i + 1
  if i == 4 || i >= cs.size || cs[i]! != '|' then return none
  let mut j := cs.size
  while j > i && (cs[j - 1]! == ' ' || cs[j - 1]! == '\t' || cs[j - 1]! == '\r') do j := j - 1
  if j <= i + 1 || cs[j - 1]! != '|' then return none
  let mut pipes := 0
  let mut bs := 0
  let mut lastUnescaped := false
  for k in [i : j] do
    let c := cs[k]!
    if c == '\\' then
      bs := bs + 1
      lastUnescaped := false
    else if c == '|' && bs % 2 == 0 then
      pipes := pipes + 1
      bs := 0
      lastUnescaped := true
    else
      bs := 0
      lastUnescaped := false
  if !lastUnescaped || pipes < 2 then return none
  return some (pipes - 1)

/-- A23B (27 Nov 2026): a GFM pipe-table delimiter row (`|---|---|`, `| :---: | ---: |`, etc.); returns its cell count. -/
private def delimCells? (line : String) : Option Nat :=
  match pipeCells? line with
  | none => none
  | some n =>
    let t := trimStr line
    let cells := (t.splitOn "|").drop 1 |>.dropLast
    if cells.length == n && cells.all fun cell =>
      let c := trimStr cell
      match c.toList with
      | ch :: rest =>
        let inner := if ch == ':' then rest else ch :: rest
        let inner := match inner.reverse with | ':' :: rs => rs.reverse | xs => xs
        !inner.isEmpty && inner.all (· == '-')
      | [] => false
    then some n else none

/-- A23B (27 Nov 2026, round 3): mark only the lines of an actual GFM pipe table. A table starts a block: its header row
    is the first line of the text or follows a blank line (so no paragraph line, and no pipe line, runs into it); the
    next line is a strict delimiter row with the header's cell count; its body is the pipe rows after the delimiter, up
    to the first line that is not one. A delimiter-shaped line anywhere else starts nothing, and wrapped prose holding
    `|` is never a table. -/
private def tableRowMask (lines : Array String) : Array Bool := Id.run do
  let mut mask := Array.replicate lines.size false
  let mut i := 0
  while i < lines.size do
    let blockStart := i == 0 || (trimStr lines[i - 1]!).isEmpty
    match pipeCells? lines[i]!, lines[i + 1]? >>= delimCells? with
    | some cols, some dcols =>
      if blockStart && cols == dcols then
        let mut j := i + 2
        while j < lines.size && (pipeCells? lines[j]!).isSome do j := j + 1
        for k in [i:j] do mask := mask.set! k true
        i := j
      else i := i + 1
    | _, _ => i := i + 1
  return mask

/-- Sentence punctuation inside a Lean code span is part of its name. When `tableRows` is true (the generated page,
    `book/I/NN.md`, only), a line break also ends the sentence at the boundary of a Markdown pipe-table row, so a row's
    label ("Its own Lean calls") is never read with a name in another row (`book/I/12.md`'s rests-on table). Records'
    notes, the commentary and the further reading are read as before: a table there stays one sentence. -/
private def sentences (s : String) (tableRows : Bool := true) : Array String := Id.run do
  let s := String.intercalate "\n" (Links.maskedLines s).toList
  let isTable := if tableRows then tableRowMask (s.splitOn "\n").toArray else #[]
  let cs := s.toList.toArray
  let mut out := #[]
  let mut cur := ""
  let mut codeTicks := 0
  let mut ln := 0
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '`' then
      let mut n := 1
      while i + n < cs.size && cs[i + n]! == '`' do n := n + 1
      if codeTicks == 0 then codeTicks := n else if codeTicks == n then codeTicks := 0
      cur := cur ++ String.ofList (List.replicate n '`')
      i := i + n
      continue
    cur := cur.push c
    let atTableBreak := c == '\n' && (isTable[ln]?.getD false || isTable[ln + 1]?.getD false)
    if codeTicks == 0 && (c == '.' || c == '!' || c == '?' || (c == '\n' && cs[i + 1]? == some '\n') || atTableBreak) then
      if !(trimStr cur).isEmpty then out := out.push (trimStr cur)
      cur := ""
    if c == '\n' then ln := ln + 1
    i := i + 1
  if !(trimStr cur).isEmpty then out := out.push (trimStr cur)
  return out
private def tokens (s : String) : Array String :=
  (extractCodeSpansMultiline s true).map (·.2.2) |>.filter (fun n => !n.contains '/' && !n.endsWith ".lean")
private def claim (s : String) : Bool :=
  -- review-b1 A23-02: a sentence keeps its line breaks (Markdown wraps prose); split words on any whitespace.
  let words := (s.toLower.toList.splitOnP Char.isWhitespace).map (fun w => w.filter Char.isAlpha |> String.ofList)
  #["apply", "applies", "applied", "use", "uses", "used", "using", "call", "calls", "called", "invoke", "invokes", "cite", "cites"].any words.contains
/-- review-b1 A23-03: a marker is a whole word or phrase of the prose, outside code spans (`trivially` holds
    `via`, `breaches` holds `reaches`, `Elements.via_x` is a name, not a marker). -/
private def indirect (s : String) : Bool := Id.run do
  let mut prose := ""
  let mut inCode := false
  for c in s.toList do
    if c == '`' then inCode := !inCode; prose := prose.push ' '
    else if !inCode then prose := prose.push c
  let words := ((prose.toLower.toList.splitOnP (fun c => !c.isAlpha)).map String.ofList).filter (!·.isEmpty)
  let phrase := fun (p : String) =>
    let ps := p.splitOn " "
    (List.range words.length).any (fun i => (words.drop i).take ps.length == ps)
  return #["through", "beneath", "via", "rests on", "reaches", "inside", "by way of"].any phrase
private def sentenceSha (s : String) := ((Base.Sha256.digest (Fidelity.norm s).toUTF8).take 16).toString

private structure Exemption where
  unitName : String
  file : String
  sentence : String
  name : String
  deriving Inhabited
private def parseExemptions (s : String) : Except String (Array Exemption) := do
  let d ← parseTomlStr s
  let some rows := valField? d "claim" >>= valList? | throw "expected [[claim]] rows"
  if rows.isEmpty then throw "empty claim exemptions"
  let mut out := #[]
  for r in rows do
    let some unitName := valFieldStr? r "unit" | throw "missing unit"
    let some file := valFieldStr? r "file" | throw "missing file"
    let some sentence := valFieldStr? r "sentence_sha" | throw "missing sentence_sha"
    let some name := valFieldStr? r "name" | throw "missing name"
    let some cls := valFieldStr? r "class" | throw "missing class"
    let some reviewer := valFieldStr? r "reviewer" | throw "missing reviewer"
    let some ruling := valFieldStr? r "ruling" | throw "missing ruling"
    if !isUnitId unitName || file.isEmpty || !(#["indirect", "not_claim"].contains cls) || reviewer.isEmpty || ruling.isEmpty || name.isEmpty || sentence.length != 16 || !sentence.toList.all (fun c => c.isDigit || ('a' <= c && c <= 'f')) then throw "bad claim exemption"
    out := out.push { unitName, file, sentence, name }
  return out

private def probeBody : String := r###"
open Lean
set_option maxRecDepth 8192
set_option maxHeartbeats 0
partial def mvars (e : Expr) : Array MVarId :=
  match e with
  | .mvar m => #[m]
  | .app f a => mvars f ++ mvars a
  | .lam _ d b _ | .forallE _ d b _ => mvars d ++ mvars b
  | .letE _ t v b _ => mvars t ++ mvars v ++ mvars b
  | .mdata _ b | .proj _ _ b => mvars b
  | _ => #[]
partial def walk (fm : FileMap) (tree : Elab.InfoTree) (line : Nat := 0) : Array (Nat × String) × Std.HashSet MVarId × Bool :=
  match tree with
  | .context _ t => walk fm t line
  | .hole _ => (#[], {}, false)
  | .node info children => Id.run do
    let ln := ((info.stx.getPos? true).map (fun p => (fm.toPosition p).line)).getD line
    let endLn := ((info.stx.getTailPos? true).map (fun p => (fm.toPosition p).line)).getD ln
    let mut refs := #[]
    let mut accounted : Std.HashSet MVarId := {}
    let mut hasTac := false
    for child in children.toArray do
      let (rs, ms, t) := walk fm child ln
      refs := refs ++ rs
      for m in ms.toArray do accounted := accounted.insert m
      hasTac := hasTac || t
    let add := fun (cs : Array Name) (rs : Array (Nat × String)) =>
      rs ++ cs.map (fun n => (ln, n.toString))
    match info with
    | .ofTermInfo ti =>
      if !ti.isBinder then
        if let .const n _ := ti.expr then refs := add #[n] refs
        if !hasTac && (ln == endLn || children.isEmpty) then refs := add ti.expr.getUsedConstants refs
    | .ofFieldInfo fi => refs := add #[fi.projName] refs
    | .ofTacticInfo ti =>
      let mut todo := ti.goalsBefore.toArray
      let mut seen : Std.HashSet MVarId := {}
      while !todo.isEmpty do
        let m := todo.back!
        todo := todo.pop
        if seen.contains m then continue
        seen := seen.insert m
        if (ti.mctxBefore.getExprAssignmentCore? m).isSome then continue
        if let some e := ti.mctxAfter.getExprAssignmentCore? m then
          if !accounted.contains m then
            accounted := accounted.insert m
            refs := add e.getUsedConstants refs
          for sub in mvars e do todo := todo.push sub
        else if let some d := ti.mctxAfter.getDelayedMVarAssignmentCore? m then todo := todo.push d.mvarIdPending
      hasTac := true
    | _ => pure ()
    return (refs, accounted, hasTac)
run_cmd do
  enableInitializersExecution
  let rootEnv ← getEnv
  let main := `@MAIN@
  let mut entries := #[main]
  let mut companionsOk := true
  if rootEnv.contains (Name.str main "porism") then entries := entries.push (Name.str main "porism")
  if rootEnv.contains `Elements.companions then
    let comps ← Elab.Command.liftTermElabM do
      unsafe Meta.evalExpr (List (Name × String))
        (mkApp (mkConst ``List [Level.zero]) (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Name) (mkConst ``String)))
        (mkConst `Elements.companions)
    for (n, label) in comps do
      if label.startsWith "@REF@ " || n.getPrefix == main then
        match n with
        | .str p last =>
          if p != main || last == "porism" || label != s!"@REF@ {last}" || !rootEnv.contains n then companionsOk := false
        | _ => companionsOk := false
      if label.startsWith "@REF@ " then entries := entries.push n
  let rel := "@REL@"
  let src ← IO.FS.readFile rel
  let ic := Parser.mkInputContext src rel
  let (header, ps, hm) ← Parser.parseHeader ic
  let opts := Options.empty.setBool `Elab.async false
  let (env, hm) ← Elab.processHeader header opts hm ic (mainModule := `@MODULE@)
  let state := { Elab.Command.mkState env hm opts with infoState := { enabled := true } }
  let st ← Elab.IO.processCommands ic ps state
  if st.commandState.messages.hasErrors then throwError "proposition elaboration failed"
  let env := st.commandState.env
  let probeEnv ← getEnv
  setEnv env
  let some _ := env.find? main | throwError "missing main theorem"
  let some dr ← findDeclarationRanges? main | throwError "missing main declaration range"
  setEnv probeEnv
  let mut refs : Array (Nat × String) := #[]
  for tree in st.commandState.infoState.trees do refs := refs ++ (walk ic.fileMap tree).1
  let mut names : Array Json := #[]
  let mut own : Array Name := #[]
  for (n, ci) in rootEnv.constants.toList do
    if (rootEnv.getModuleIdxFor? n).isSome then names := names.push (Json.str n.toString)
    if main.isPrefixOf n then
      own := own ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
  for n in entries do
    if let some ci := rootEnv.find? n then
      own := own ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
  for (n, ci) in env.constants.toList do
    names := names.push (Json.str n.toString)
    if (env.getModuleIdxFor? n).isNone then
      own := own ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
  IO.println ("V1-A23\t" ++ (Json.mkObj [
    ("names", Json.arr names), ("refs", Json.arr (refs.map (fun (ln, n) => Json.arr #[toJson ln, Json.str n]))),
    ("own", Json.arr (own.map (fun n => Json.str n.toString))),
    ("entries", Json.arr (entries.map (fun n => Json.str n.toString))),
    ("companions_ok", Json.bool companionsOk),
    ("start", toJson dr.selectionRange.endPos.line), ("col", toJson dr.selectionRange.endPos.column), ("end", toJson dr.range.endPos.line)]).compress)
"###

private def parseFacts (s : String) (_u : BookIUnit) : Except String Facts := do
  let d ← parseJsonStr s
  let strings := fun k => do
    let some xs := valField? d k >>= valList? | throw s!"missing array {k}"
    xs.mapM fun v => match valStr? v with | some s => pure s | none => throw "nonstring name"
  let names ← strings "names"
  if names.isEmpty then throw "empty environment names"
  let ownUses ← strings "own"
  let entries ← strings "entries"
  let some (.bool companionsOk) := valField? d "companions_ok" | throw "missing companion validation"
  let some rs := valField? d "refs" >>= valList? | throw "missing references"
  let refs ← rs.mapM fun r => do
    let some xs := valList? r | throw "bad reference"
    let some ln := xs[0]? >>= Base.Value.integer? | throw "bad reference line"
    let some name := xs[1]? >>= valStr? | throw "bad reference name"
    return (ln.toNat, name)
  let nat := fun k => do
    let some n := valField? d k >>= Base.Value.integer? | throw s!"missing {k}"
    return n.toNat
  let start ← nat "start"
  let col ← nat "col"
  let endLine ← nat "end"
  if start == 0 || endLine < start then throw "invalid main range"
  return { names, refs, ownUses, entries, companionsOk, pm := { exists_ := true, selEndLine := start, selEndCol := col, endLine := endLine } }

private def fresh (inp : CoreIn) (u : BookIUnit) : IO (Except CoreOut Facts) := do
  let mod := s!"Elements.BookI.Prop{pad2 u.num}"
  let rel := s!"Elements/BookI/Prop{pad2 u.num}.lean"
  if !(← isPathDir (inp.tree / "Elements")) then return .error (.ofFindings #[inputMissing "Elements" "missing Elements tree"])
  let files := (← walkRegularFiles (inp.tree / "Elements")).filter (·.endsWith ".lean")
  if files.isEmpty then return .error (.ofFindings #[inputEmpty "Elements" "no Elements modules"])
  let modules := #["Elements"] ++ files.map (fun f => "Elements." ++ ((f.dropEnd 5).toString.replace "/" "."))
  let imports := String.intercalate "\n" (modules.toList.map ("import " ++ ·))
  -- review-b1 X-1 (ADAPT A-23 item 4), until the tier-lean step lands: build in a private copy outside the judged
  -- tree, removed afterwards; nothing is written under `inp.tree`.
  if let .error f ← Shared.validateBuildInputs inp.tree then return .error (.ofFindings #[f])
  IO.FS.withTempDir fun stage => do
    stageCopy inp.tree stage
    let dir := stage / s!".v1-work/A23/{pad2 u.num}"
    IO.FS.createDirAll dir
    IO.FS.writeFile (dir / "Probe.lean") ("import Lean\n" ++ imports ++ "\n" ++ probeBody.replace "@REL@" rel |>.replace "@MODULE@" mod |>.replace "@REF@" u.short |>.replace "@MAIN@" s!"Elements.BookI.Prop{u.num}")
    let lake ← resolveTool "lake"
    let env ← cleanToolEnv
    for (step, args) in #[("a23_build", #["build"] ++ modules), ("a23_elab", #["env", "lean", s!".v1-work/A23/{pad2 u.num}/Probe.lean"])] do
      let limit ← resolveStepTimeoutMs step inp.timeoutMs? inp.stepTimeouts
      let r ← runProcTimed lake args (some stage) env (some limit)
      if r.timedOut then return .error (.ofTimeout step "direct-use elaboration exceeded limit")
      if r.exitCode != 0 then return .error (.ofFindings #[{ key := "elab", msg := s!"{step} exit {r.exitCode}: {clipStr (r.stderr ++ r.stdout) 300}" }])
      if step == "a23_elab" then
        let ls := (r.stdout.splitOn "\n").filter (·.startsWith "V1-A23\t")
        if ls.length != 1 then return .error (.ofFindings #[inputMalformed "elaboration" "expected exactly one reference table"])
        match parseFacts ((ls[0]!.drop 7).toString) u with
        | .ok f =>
          let main := s!"Elements.BookI.Prop{u.num}"
          if !f.companionsOk || f.entries.any (fun n => !f.names.contains n || (n != main && !n.startsWith (main ++ "."))) then
            return .error (.ofFindings #[inputMalformed "Elements/Companions.lean" "companion name, namespace or reference disagrees with the unit"])
          return .ok f
        | .error e => return .error (.ofFindings #[inputMalformed "elaboration" e])
    return .error (.ofFindings #[{ key := "elab", msg := "no elaboration data" }])

private def checkCore (prose : Bool) (inp : CoreIn) (u : BookIUnit) : IO CoreOut := do
  let record := s!"review/I/{pad2 u.num}.toml"
  let leanRel := s!"Elements/BookI/Prop{pad2 u.num}.lean"
  let rels := #[record, leanRel, s!"mishnah/I/{pad2 u.num}.md", s!"reading/I/{pad2 u.num}.md", s!"book/I/{pad2 u.num}.md", "Elements/Companions.lean", "Elements.lean"]
  let mut texts := #[]
  let mut fs := #[]
  for rel in rels do
    -- review-b1 A23-01: the record edge reads only what its `from` covers (record, Lean, companions, root);
    -- the prose files belong to the prose edge, whose target is downstream of them.
    if !prose && (rel.startsWith "mishnah/" || rel.startsWith "reading/" || rel.startsWith "book/") then
      texts := texts.push ""
      continue
    match ← inp.readDeclared rel with
    | .error f => fs := fs.push f; texts := texts.push ""
    | .ok s =>
      if (trimStr s).isEmpty then fs := fs.push (inputEmpty rel "empty declared input")
      texts := texts.push s
  if !fs.isEmpty then return .ofFindings fs
  let rd ← match parseTomlStr texts[0]! with
    | .ok d => pure d | .error e => return .ofFindings #[inputMalformed record e]
  let passages ← match valField? rd "passage" with
    | none => pure #[]
    | some (.list ps) => pure ps
    | _ => return .ofFindings #[inputMalformed record "passage is not an array"]
  for p in passages do
    for k in #["at", "kind", "note"] do
      if (valFieldStr? p k).isNone then return .ofFindings #[inputMalformed record s!"passage lacks string {k}"]
    if let some h := valField? p "helper" then
      if (valStr? h).isNone then return .ofFindings #[inputMalformed record "helper is not a string"]
  let mut exemptions := #[]
  if let some pd := inp.policy? then
    let p := pd / "control-data/use-claims.toml"
    if ← p.pathExists then
      let txt ← match ← readUtf8File p with
        | .ok s => pure s | .error e => return .ofFindings #[inputUnreadable "policy/control-data/use-claims.toml" e]
      if (trimStr txt).isEmpty then return .ofFindings #[inputEmpty "policy/control-data/use-claims.toml" "empty optional exemption file"]
      match parseExemptions txt with
      | .ok es => exemptions := es.filter (·.unitName == u.short)
      | .error e => return .ofFindings #[inputMalformed "policy/control-data/use-claims.toml" e]
  let f ← match ← fresh inp u with
    | .ok f => pure f | .error e => return e
  let rs ← match runs (proofBodyAfterDecl texts[1]! f.pm) f.pm.selEndLine with
    | .ok r => pure r | .error e => return .ofFindings #[inputMalformed leanRel e]
  let sc := (Fidelity.scan texts[1]!).toOption.getD {}
  let (_, opens) := collectCodeTokensAndOpens (String.ofList sc.code.toList)
  let ns := #[s!"Elements.BookI.Prop{u.num}", "Elements.BookI", "Elements", "Elements.Tacit"] ++ opens
  if !prose then
    for p in passages do
      let helper := (valFieldStr? p "helper").getD ""
      if helper.isEmpty then continue
      let atText := (valFieldStr? p "at").getD ""
      let anchor := selector atText
      let some run := runFor rs atText | fs := fs.push { key := s!"at_unmatched:{anchor}", msg := s!"unmatched or ambiguous passage '{atText}'" }; continue
      let nsFound := resolve f ns helper
      if nsFound.isEmpty then fs := fs.push { key := mkKey "unresolved" [anchor, tokAnchor helper], msg := s!"{helper} beneath '{atText}': helper resolves to no constant" }
      else if nsFound.size > 1 then fs := fs.push { key := mkKey "ambiguous" [anchor, tokAnchor helper], msg := s!"{helper} beneath '{atText}': helper resolves to several constants" }
      -- A23B (27 Nov 2026): a carried passage with no Lean beneath it names the proposition's porism or one of its
      -- companions, proved as its own theorem (review/SCHEMA.md, `helper`; E11's `carriedStandalone`; S07's
      -- helper_calls), which is no claim of a call beneath the passage: the prose edge already reads it so (`f.entries`).
      -- Any carried passage with Lean beneath it, any non-entry carried helper, and every helper of another kind is
      -- still held to the run.
      else if (valFieldStr? p "kind") == some "carried" && run.lines.isEmpty && nsFound[0]! != s!"Elements.BookI.Prop{u.num}" && f.entries.contains nsFound[0]! then pure ()
      else if !(runUses f run).contains nsFound[0]! then fs := fs.push { key := mkKey "not_direct" [anchor, tokAnchor nsFound[0]!], msg := s!"{nsFound[0]!} (helper {helper}) is not directly elaborated beneath '{atText}'" }
  else
    let mut proseTexts : Array (String × String × Option Run) := #[]
    for p in passages do
      proseTexts := proseTexts.push (record, (valFieldStr? p "note").getD "", runFor rs ((valFieldStr? p "at").getD ""))
    for i in [2:5] do proseTexts := proseTexts.push (rels[i]!, texts[i]!, none)
    for e in exemptions do
      if !proseTexts.any (fun (file, txt, _) => file == e.file && (sentences txt (file == rels[4]!)).any (fun sent => sentenceSha sent == e.sentence && (tokens sent).contains e.name)) then
        fs := fs.push { key := mkKey "stale_exemption" ["h" ++ e.sentence], msg := s!"exempted sentence is absent from {e.file}" }
    for (file, txt, run) in proseTexts do
      for sent in sentences txt (file == rels[4]!) do
        if !claim sent || indirect sent then continue
        for token in tokens sent do
          if exemptions.any (fun e => e.file == file && e.name == token && e.sentence == sentenceSha sent) then continue
          let found := resolve f ns token
          if found.size == 1 && f.entries.contains found[0]! then continue
          let key := if found.isEmpty then mkKey "prose_unresolved" [file, tokAnchor token]
            else if found.size > 1 then mkKey "prose_ambiguous" [file, tokAnchor token]
            else if (if file == record then run.map (fun r => runUses f r) |>.getD #[] else f.ownUses).contains found[0]! then ""
            else mkKey "prose_not_direct" [file, tokAnchor found[0]!]
          if !key.isEmpty && !fs.any (·.key == key) then fs := fs.push { key, msg := s!"{file}: claimed direct use of {token} (resolved {(found[0]?).getD token}) is not established" }
  return .ofFindings fs

def recordCore (inp : CoreIn) (u : BookIUnit) : IO CoreOut := Shared.withTreeInputs inp do
  try return safeKeys (← checkCore false inp u)
  catch e => return .ofFindings #[inputUnreadable "elaboration" s!"cannot collect elaboration input: {e}"]
def proseCore (inp : CoreIn) (u : BookIUnit) : IO CoreOut := Shared.withTreeInputs inp do
  try return safeKeys (← checkCore true inp u)
  catch e => return .ofFindings #[inputUnreadable "elaboration" s!"cannot collect elaboration input: {e}"]

def control : Control := {
  id := "A-23", family := "edition", scope := "unit", control := "Stated direct lemma applications are direct at the named step"
  redWhen := "structured or prose direct-use claim is false", upstream := "Lean elaboration, record, commentary and page", release := "all"
  note := "Local InfoTree collection replaces the private ProofRuns interface absent in this E1 snapshot"
  edges := #[
    { id := "direct_use_record", check := "direct_use_record", fromPats := #["proof:u", "foundations", "companions", "policy"], toPat := "record:u", status := .built, order := 320 },
    { id := "direct_use_prose", check := "direct_use_prose", fromPats := #["proof:u", "foundations", "companions", "record:u", "commentary:u", "policy"], toPat := "page:u", status := .built, order := 330 }]
  routes := #[
    { check := "direct_use_record", clean := "testdata/chain/A-23/clean", plant := "testdata/chain/A-23/plant-not-direct", target := "record:I.1", key := "not_direct:h9ec01c4fee3a:Elements.Postulate1" },
    { check := "direct_use_prose", clean := "testdata/chain/A-23/clean", plant := "testdata/chain/A-23/plant-prose", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    -- A23B (27 Nov 2026): a carried porism or companion proved as its own theorem, beneath a run with no Lean, is green;
    -- the same passage of kind `helper` is red (fixes/v1-a23b-test.lean).
    { check := "direct_use_record", clean := "testdata/chain/A-23/clean-carried-porism", plant := "testdata/chain/A-23/plant-helper-porism", target := "record:I.15", key := "not_direct:h31887373bdeb:Elements.BookI.Prop15.porism" },
    { check := "direct_use_record", clean := "testdata/chain/A-23/clean-carried-companion", plant := "testdata/chain/A-23/plant-helper-companion", target := "record:I.15", key := "not_direct:h31887373bdeb:Elements.BookI.Prop15.extra" },
    -- A23B: the generated page's rests-on table (book/I/12.md as rendered) is read row by row; a claim and its name in
    -- one row is red. A table in a record's note is read as before.
    { check := "direct_use_prose", clean := "testdata/chain/A-23/clean-rendered-I12", plant := "testdata/chain/A-23/plant-rendered-I12-direct", target := "page:I.12", key := "prose_not_direct:book/I/12.md:Elements.Tacit.superposition" },
    { check := "direct_use_prose", clean := "testdata/chain/A-23/clean-table-note", plant := "testdata/chain/A-23/plant-table-note", target := "page:I.1", key := "prose_not_direct:review/I/01.toml:Elements.Postulate2" }]
  plants := #[
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-workspace-file", target := "record:I.1", key := "input_unreadable:elaboration" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-numeric-token", target := "page:I.1", key := "prose_unresolved:reading/I/01.md:h5feceb66ffc8" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-probe-name", target := "page:I.1", key := "prose_unresolved:reading/I/01.md:walk" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-foreign-companion", target := "page:I.1", key := "input_malformed:Elements/Companions.lean" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-root-missing", target := "record:I.1", key := "input_missing:Elements.lean" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-ambiguous-unused", target := "record:I.1", key := "ambiguous:h9ec01c4fee3a:Postulate1" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-stale-exemption", target := "page:I.1", key := "stale_exemption:h0000000000000000" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-bad-exemption", target := "page:I.1", key := "input_malformed:policy/control-data/use-claims.toml" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-empty-exemption", target := "page:I.1", key := "input_empty:policy/control-data/use-claims.toml" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-other-step", target := "record:I.1", key := "not_direct:h9ec01c4fee3a:Elements.Postulate1" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-companions-missing", target := "record:I.1", key := "input_missing:Elements/Companions.lean" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-shifted", target := "record:I.1", key := "not_direct:h9ec01c4fee3a:Elements.Postulate1" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-at", target := "record:I.1", key := "at_unmatched:h989950c41830" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-reading-missing", target := "page:I.1", key := "input_missing:reading/I/01.md" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-record-missing", target := "record:I.1", key := "input_missing:review/I/01.toml" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-lean-missing", target := "record:I.1", key := "input_missing:Elements/BookI/Prop01.lean" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-mishnah-missing", target := "page:I.1", key := "input_missing:mishnah/I/01.md" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-missing", target := "page:I.1", key := "input_missing:book/I/01.md" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-unreadable", target := "record:I.1", key := "input_unreadable:review/I/01.toml" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-malformed", target := "record:I.1", key := "input_malformed:review/I/01.toml" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-empty", target := "record:I.1", key := "input_empty:review/I/01.toml" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-prose-wrapped", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-prose-trivially", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    -- ADAPT E-e: the same two exemption rows in both orders (and a blank line more) give the same key.
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-exemptions-order-a", target := "page:I.1", key := "stale_exemption:h0000000000000000" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-exemptions-order-b", target := "page:I.1", key := "stale_exemption:h0000000000000000" },
    -- A23B (27 Nov 2026): the carried exemption is E11's standalone case only: a run with Lean beneath it (`skip`), a
    -- helper that is no entry of the unit, the main theorem, and a passage of another kind stay held to the run.
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-carried-entry-nonempty", target := "record:I.15", key := "not_direct:h31887373bdeb:Elements.BookI.Prop15.porism" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-carried-nonentry", target := "record:I.15", key := "not_direct:h31887373bdeb:Elements.BookI.Prop15.local" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-carried-main", target := "record:I.15", key := "not_direct:h31887373bdeb:Elements.BookI.Prop15" },
    { check := "direct_use_record", fixture := "testdata/chain/A-23/plant-different-porism", target := "record:I.15", key := "not_direct:h31887373bdeb:Elements.BookI.Prop15.porism" },
    -- A23B: a `|` that is no table splits nothing (wrapped prose, an escaped pipe, a leading pipe, |AB| = |CD|).
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-prose-pipe", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-prose-escaped-pipe", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-prose-leading-pipe", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-prose-pipe-start", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-prose-pipe-end", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-prose-pipe-both", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-prose-pipe-both-page", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    -- A23B: a claim and its name in one table row stay red (reading, page); a table in a note or the reading is one
    -- sentence, as before (a claim in its header or lead-in line still reaches the name).
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-table-row", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-table-row-page", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-note-table-header", target := "page:I.1", key := "prose_not_direct:review/I/01.toml:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-note-table-leadin", target := "page:I.1", key := "prose_not_direct:review/I/01.toml:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-reading-table-header", target := "page:I.1", key := "prose_not_direct:reading/I/01.md:Elements.Postulate2" },
    -- A23B round 3 (review3 HOLES R1-R3): on the page, no table without a header and a strict delimiter of the same cell
    -- count (escaped pipes are content), at most 3 spaces in and no tab, starting a block.
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-header-width", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-header-escaped-pipe", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-col-mismatch-1v2", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-col-mismatch-2v1", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-col-mismatch-geom-3v1", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-col-mismatch-escaped-pipe", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-trailing-escaped-pipe", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-indented-4sp-cont", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-indented-4sp-block", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-indented-tab", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-header-4sp-delim-0sp", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-late-delimiter", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-paragraph-header", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    -- A23B round 4: a carriage return inside a row (before the delimiter's hyphens, inside the header, before its
    -- trailing space) makes it no row; a CR at a CRLF line end does not (clean-page-table-crlf, and the other clean
    -- tables no route pairs, are green in fixes/v1-a23b-test.lean).
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-cr-in-delimiter", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-cr-in-header", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" },
    { check := "direct_use_prose", fixture := "testdata/chain/A-23/plant-page-cr-before-trailing-space", target := "page:I.1", key := "prose_not_direct:book/I/01.md:Elements.Postulate2" }]
  inputs := #["lakefile.toml", "lean-toolchain", "lakefile.lean", "lake-manifest.json", "review/I/NN.toml", "Elements.lean", "Elements/BookI/PropNN.lean", "Elements/Companions.lean", "Elements/**/*.lean", "mishnah/I/NN.md", "reading/I/NN.md", "book/I/NN.md", "--policy:control-data/use-claims.toml (optional)"]
  causes := #["not_direct", "at_unmatched", "unresolved", "ambiguous", "prose_not_direct", "prose_unresolved", "prose_ambiguous", "stale_exemption", "elab"]
  cores := #[("direct_use_record", .unit recordCore), ("direct_use_prose", .unit proseCore)]
}
end V1.Controls.A23

/-! ## Adapter -/
