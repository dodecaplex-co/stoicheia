import V1.Controls.A13

namespace V1.Controls.A36
open V1 V1.Chain V1.Controls A13

/-! ## Core -/

private def treeToml (inp : CoreIn) (p : String) : IO (Except Finding Base.Value) := do
  return (← readTree inp p) >>= toml p
private def policyToml (inp : CoreIn) (p : String) : IO (Except Finding Base.Value) := do
  return (← readPolicy inp p) >>= toml ("policy/" ++ p)
private def takeSection (txt start next : String) : Option String := do
  let rest ← (txt.splitOn start)[1]?
  return (rest.splitOn next).headD rest
private def mdCell (s : String) : String := norm (s.replace "`" "" |>.replace "**" "")

def mdTable (txt caption : String) : Except Finding (Array (Array String)) := do
  if (txt.splitOn caption).length != 2 then throw (inputMalformed "AXIOMS.md" "missing/duplicate table caption")
  let some after := (txt.splitOn caption)[1]? | throw (inputMalformed "AXIOMS.md" s!"missing {caption}")
  let mut rows := #[]
  let mut begun := false
  for line in after.splitOn "\n" do
    let t := trimStr line
    if t.startsWith "|" then
      begun := true
      let cells := (t.splitOn "|").toArray
      if cells.size < 3 || !t.endsWith "|" then throw (inputMalformed "AXIOMS.md" "table shape")
      let cells := (cells.extract 1 (cells.size-1)).map mdCell
      if cells.all (fun c => c.toList.all (fun ch => ch == '-' || ch == ':' || ch.isWhitespace)) then continue
      rows := rows.push cells
    else if begun then break
  if rows.size < 2 then throw (inputMalformed "AXIOMS.md" "table has no rows")
  let width := rows[0]!.size
  if rows.any (·.size != width) then throw (inputMalformed "AXIOMS.md" "ragged table")
  return rows.extract 1 rows.size

structure S1Item where
  name : String
  group : String
  gloss : String
  firstUse : String
  degree : Bool
  dagger : Bool
  deriving Inhabited

private def groupKey (heading : String) : String :=
  if containsSub heading.toLower "postulates" then "postulates"
  else if containsSub heading.toLower "definition" then "definition"
  else if containsSub heading.toLower "tacit" then "tacit" else "unknown"

private def bookRefOrder (s : String) : Option Nat := do
  let [book, number] := s.splitOn "." | none
  let n ← number.toNat?
  if n == 0 then none
  let rank ← match book with | "I" => some 0 | "II" => some 1 | "III" => some 2 | _ => none
  return rank * 1000 + n

private def parseS1 (text : String) : Except Finding (Nat × Array (String × Nat) × Array S1Item) := do
  let a := "AXIOMS.md"
  let some sec := takeSection text "## 1. The " "\n## 2." | throw (inputMalformed a "missing section 1")
  let some total := ((sec.splitOn "\n").headD "").toNat? | throw (inputMalformed a "section 1 total")
  let mut group := ""
  let mut headings := #[]
  let mut raws : Array (String × String) := #[]
  for line in sec.splitOn "\n" do
    let t := trimStr line
    if t.startsWith "### " then
      group := groupKey t
      let some cntText := (t.splitOn "(").getLast? | throw (inputMalformed a "group count")
      let some cnt := (cntText.replace ")" "").toNat? | throw (inputMalformed a "group count")
      if group == "unknown" then throw (inputMalformed a "unknown group")
      headings := headings.push (group, cnt)
    else
      let lead := (t.splitOn ". ").headD ""
      if lead.toNat?.isSome && containsSub t "`" then
        if group.isEmpty then throw (inputMalformed a "item outside group")
        raws := raws.push (group, t)
      else if !line.isEmpty && line.startsWith " " && !raws.isEmpty then
        let (g, old) := raws.back!
        raws := raws.set! (raws.size-1) (g, old ++ " " ++ t)
  if raws.isEmpty || headings.isEmpty || !unique (headings.map (·.1)) then throw (inputMalformed a "empty/duplicate groups")
  let mut items := #[]
  for (g, raw) in raws do
    let bits := raw.splitOn "`"
    let some name := bits[1]? | throw (inputMalformed a "item name")
    let some rest := bits[2]? | throw (inputMalformed a "item gloss")
    let uses := rest.splitOn "First used in "
    if uses.length != 2 then throw (inputMalformed a "first use")
    let useText := trimStr uses[1]!
    let degree := containsSub useText "°"
    let useText := useText.replace "°" ""
    let useText := if useText.endsWith "." then String.ofList useText.toList.dropLast else useText
    if (bookRefOrder useText).isNone then throw (inputMalformed a "first use ref")
    let gloss := norm ((uses.headD "").trimAscii.toString)
    let gloss := if gloss.startsWith ". " then String.ofList (gloss.toList.drop 2) else gloss
    if name.isEmpty || gloss.isEmpty then throw (inputMalformed a "empty name/gloss")
    items := items.push { name, group := g, gloss, firstUse := useText, degree, dagger := containsSub (bits.headD "") "†" }
  return (total, headings, items)

private def firstUse (facts : Base.Value) (name : String) : Except Finding (String × Bool) := do
  let entries ← arr "facts.json" facts "propositions"
  let mut props : Array Base.Value := #[]
  for p in entries do
    let kind ← str "facts.json" p "kind"
    if kind != "proposition" then continue
    let ref ← str "facts.json" p "ref"
    if (bookRefOrder ref).isNone then throw (inputMalformed "facts.json" "invalid proposition reference")
    let _ ← strings "facts.json" p "axioms"
    let _ ← strings "facts.json" p "own_axioms"
    props := props.push p
  if props.isEmpty then throw (inputEmpty "facts.json" "no propositions")
  props := props.qsort fun a b =>
    (bookRefOrder ((valFieldStr? a "ref").getD "")).getD 0 < (bookRefOrder ((valFieldStr? b "ref").getD "")).getD 0
  for p in props do
    let ref ← str "facts.json" p "ref"
    let axioms ← if (valField? p "axioms").isSome then strings "facts.json" p "axioms" else pure #[]
    let commons ← if (valField? p "common_notions").isSome then strings "facts.json" p "common_notions" else pure #[]
    if (axioms ++ commons).contains name then
      let cites ← strings "facts.json" p "own_axioms"
      return (ref, !cites.contains name && !cites.contains ("Elements." ++ name))
  -- A lock axiom not yet used in Book I has no first use in the release facts.
  return ("unused", false)

def s1Core (inp : CoreIn) : IO CoreOut := do
  let result : ExceptT Finding IO CoreOut := do
    let page ← ExceptT.mk (readTree inp "AXIOMS.md")
    let lock ← ExceptT.mk (treeToml inp "Certificate/axioms.lock")
    let factsTxt ← ExceptT.mk (readTree inp "facts.json")
    let facts ← json "facts.json" factsTxt
    let policy ← ExceptT.mk (policyToml inp "AXIOMS-GLOSS.toml")
    let a := "policy/AXIOMS-GLOSS.toml"
    onlyKeys a policy #["schema", "groups", "edition_own", "gloss"]
    if valFieldStr? policy "schema" != some "stoicheia.axioms-gloss/1" then throw (inputMalformed a "schema")
    let some axes := valField? lock "axioms" >>= valDict? | throw (inputMalformed "Certificate/axioms.lock" "axioms")
    if axes.isEmpty || axes.any (fun (_, v) => (valStr? v).isNone) then throw (inputMalformed "Certificate/axioms.lock" "empty/invalid axioms")
    let some groups := valField? policy "groups" | throw (inputMalformed a "groups")
    onlyKeys a groups #["postulates", "definition", "tacit"]
    let mut groupNames := #[]
    for g in #["postulates", "definition", "tacit"] do
      for n in (← strings a groups g) do groupNames := groupNames.push (n, g)
    if !unique (groupNames.map (·.1)) || sortStrs (groupNames.map (·.1)) != sortStrs (axes.map (·.1)) then throw (inputMalformed a "groups do not partition lock")
    let own ← strings a policy "edition_own"
    if !unique own || own.any (fun n => !axes.any (·.1 == n)) then throw (inputMalformed a "edition_own")
    let glossRows ← arr a policy "gloss"
    let mut seen := #[]
    for r in glossRows do
      onlyKeys a r #["name", "statement_sha256", "gloss_sha256", "reviewer", "reviewed_at"]
      let n ← str a r "name"
      let _ ← str a r "reviewer"
      let reviewedTime ← str a r "reviewed_at"
      if (parseRfc3339 reviewedTime).isNone then throw (inputMalformed a "reviewed_at")
      for field in #["statement_sha256", "gloss_sha256"] do
        if !isHexLower64 (← str a r field) then throw (inputMalformed a "digest")
      seen := seen.push n
    if !unique seen || seen.any (fun n => !axes.any (·.1 == n)) then throw (inputMalformed a "extra/duplicate gloss")
    let (total, headings, items) ← parseS1 page
    let mut fs := #[]
    if total != axes.size then fs := fs.push (finding "s1_total")
    for prose in (page.splitOn "rests on ").drop 1 do
      let token := ((norm prose).splitOn " ").headD ""
      if let some count := token.toNat? then
        if count != axes.size then fs := fs.push (finding "s1_total")
    for (g, n) in headings do
      if n != (items.filter (·.group == g)).size then fs := fs.push (finding "s1_group_count" [g])
    for (name, statement) in axes do
      let namedItems := items.filter (·.name == name)
      if namedItems.isEmpty then fs := fs.push (finding "s1_name_missing" [declAnchor name])
      if namedItems.size > 1 then fs := fs.push (finding "s1_name_twice" [declAnchor name])
      for item in namedItems do
        if !(groupNames.contains (name, item.group)) then fs := fs.push (finding "s1_group" [declAnchor name])
        if item.dagger != own.contains name then fs := fs.push (finding "s1_dagger" [declAnchor name])
        let (ref, degree) ← firstUse facts name
        if item.firstUse != ref then fs := fs.push (finding "s1_first_use" [declAnchor name])
        if item.degree != degree then fs := fs.push (finding "s1_degree" [declAnchor name])
        match glossRows.find? (fun r => valFieldStr? r "name" == some name) with
        | none => fs := fs.push (finding "s1_gloss_unbound" [declAnchor name])
        | some row =>
          if valFieldStr? row "statement_sha256" != some (Base.Sha256.digest ((valStr? statement).getD "").toUTF8) ||
              valFieldStr? row "gloss_sha256" != some (Base.Sha256.digest (norm item.gloss).toUTF8) then
            fs := fs.push (finding "s1_gloss_stale" [declAnchor name])
    for item in items do
      if !axes.any (·.1 == item.name) then fs := fs.push (finding "s1_name_extra" [declAnchor item.name])
    return CoreOut.ofFindings fs
  match ← result.run with
  | .error e => return red e
  | .ok out => return out

private def entryAnchor (s : String) : String := s.replace " " "_"

/-- The page's italic spans, in order: the text between a `*` and the next `*`. A `**` pair is bold: it neither opens
    nor closes a span. A `*` still open at the end of the page gives no span. -/
private def italicSpans (page : String) : Array String := Id.run do
  let cs := page.toList.toArray
  let mut spans : Array String := #[]
  let mut start? : Option Nat := none
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '*' then
      if cs[i+1]? == some '*' then
        i := i + 2
        continue
      match start? with
      | none => start? := some (i + 1)
      | some s =>
        spans := spans.push (String.ofList (cs.extract s i).toList)
        start? := none
    i := i + 1
  return spans

/-- The page names an excluded entry by an italic span that is exactly one of the three labels AXIOMS.md uses:
    `*id*`, `*One half of id*`, or `*id's ...*` (the id, `'s`, then the words of the part not taken). A span that
    merely contains the id (`*NotMetric 9*`, `*Metric 9x*`: AXD-2, Astra, round 1) or a bold `**id**` names nothing.
    Main asked for the literal `*id*` alone, but the page also prints `*One half of Diagram-angle 1*` and `*Metric 5's
    upper bound, for a straight angle*` (AXD-H1). -/
private def namedInItalics (page id : String) : Bool :=
  let poss := id ++ "'s "
  (italicSpans page).any fun sp =>
    sp == id || sp == ("One half of " ++ id) ||
      (sp.startsWith poss && !(trimStr (String.ofList (sp.toList.drop poss.length))).isEmpty)

/-- Table B's numbers for a set of entries: entries, assumed, part, proved, meaning, logic. Each entry counts by its
    status, one with a named excluded part (`excluded` neither empty nor `all`) too: AXIOMS.md counts it "in the table
    where the rest of it stands" (AXD-H1, R708.4). A whole exclusion (`excluded = "all"`) keeps an assumed or proved
    entry out of its column; one in part, meaning or logic is still counted here, and `systemCore` refuses it
    (`excluded_as_covered`, AXD-1). -/
private def counts (entries : Array Base.Value) : Array Nat :=
  let whole := fun (e : Base.Value) => (valFieldStr? e "excluded").getD "" == "all"
  #[entries.size,
    (entries.filter (fun e => valFieldStr? e "status" == some "assumed" && !whole e)).size,
    (entries.filter (fun e => valFieldStr? e "status" == some "part")).size,
    (entries.filter (fun e => valFieldStr? e "status" == some "proved" && !whole e)).size,
    (entries.filter (fun e => valFieldStr? e "status" == some "meaning")).size,
    (entries.filter (fun e => valFieldStr? e "status" == some "logic")).size]

def systemCore (inp : CoreIn) (envTheorems : Std.HashSet String := {}) : IO CoreOut := do
  let result : ExceptT Finding IO CoreOut := do
    let page ← ExceptT.mk (readTree inp "AXIOMS.md")
    if !(containsSub page "## 4. Our set beside System E") then throw (inputMalformed "AXIOMS.md" "section 4")
    let lock ← ExceptT.mk (treeToml inp "Certificate/axioms.lock")
    let some axes := valField? lock "axioms" >>= valDict? | throw (inputMalformed "Certificate/axioms.lock" "axioms")
    if axes.isEmpty then throw (inputEmpty "Certificate/axioms.lock" "no axioms")
    if axes.any (fun (n, v) => n.isEmpty || (valStr? v).isNone || (norm ((valStr? v).getD "")).isEmpty) then throw (inputMalformed "Certificate/axioms.lock" "invalid locked axiom statement")
    let factsTxt ← ExceptT.mk (readTree inp "facts.json")
    let facts ← json "facts.json" factsTxt
    let some axTypes := valField? facts "axiom_types" >>= valDict? | throw (inputMalformed "facts.json" "axiom_types")
    if axTypes.isEmpty then throw (inputEmpty "facts.json" "no axiom types")
    let some witnessRows := valField? facts "proved_rules" >>= valDict? | throw (inputMalformed "facts.json" "proved_rules")
    let witnesses := witnessRows.map (·.1)
    if witnessRows.any (fun (_, v) => (valList? v).isNone) then throw (inputMalformed "facts.json" "proved_rules axiom arrays")
    let rulesTxt ← ExceptT.mk (readPolicy inp "system-e-rules.tsv")
    let lines := splitNonEmptyLines rulesTxt
    if lines[0]? != some "id\tgroup\tsection" || lines.size < 2 then throw (inputMalformed "policy/system-e-rules.tsv" "rules header/rows")
    let mut rules : Array (String × String) := #[]
    for line in lines.extract 1 lines.size do
      let cols := line.splitOn "\t"
      if cols.length != 3 || cols.any (·.isEmpty) then throw (inputMalformed "policy/system-e-rules.tsv" "rules row")
      rules := rules.push (cols[0]!, cols[1]!)
    if !unique (rules.map (·.1)) then throw (inputMalformed "policy/system-e-rules.tsv" "duplicate rules")
    let map ← ExceptT.mk (policyToml inp "system-e-map.toml")
    let some paper := valField? map "paper" | throw (inputMalformed "policy/system-e-map.toml" "paper")
    let pa := "policy/system-e-map.toml"
    let paperId ← str pa paper "id"
    let version ← str pa paper "version"
    let digest ← str pa paper "rules_sha256"
    if !isHexLower64 digest then throw (inputMalformed pa "rules digest")
    let entries ← arr pa map "entry"
    let ours ← arr pa map "ours"
    if entries.isEmpty || ours.isEmpty then throw (inputEmpty pa "empty inventory")
    let policy ← ExceptT.mk (policyToml inp "SYSTEM-E.toml")
    let pol := "policy/SYSTEM-E.toml"
    let excluded ← strings pol policy "excluded"
    let tokens ← strings pol policy "pi1_tokens"
    if tokens.isEmpty then throw (inputEmpty pol "no Pi1 tokens")
    let some (.int excludedCount) := valField? policy "expected_excluded" | throw (inputMalformed pol "expected_excluded")
    if excludedCount < 1 || excludedCount.toNat != excluded.size || !unique excluded then throw (inputMalformed pol "excluded set/count")
    let _ ← str pol policy "authority"
    let evidence ← str pol policy "evidence"
    let ev := evidence.splitOn "@"
    if ev.length != 2 || !canonical ev[0]! || !isHexLower64 ev[1]! then throw (inputMalformed pol "evidence binding")
    let evText ← ExceptT.mk (readEvidence inp ev[0]!)
    let readsPath ← str pol policy "paper_reads"
    let readsAnchor := pathAnchor ("policy/" ++ readsPath)
    let reads ← ExceptT.mk (policyToml inp readsPath)
    let receipts ← arr readsAnchor reads "read"
    let mut fs := #[]
    if digest != Base.Sha256.digest rulesTxt.toUTF8 then fs := fs.push (finding "rules_digest")
    let ids ← entries.mapM (fun e => str pa e "id")
    for id in (rules.map (·.1) ++ ids).toList.eraseDups do
      if (ids.filter (· == id)).size != 1 || !(rules.map (·.1)).contains id then fs := fs.push (finding "entry_set" [entryAnchor id])
    let mut excludedEntries := #[]
    for e in entries do
      let id ← str pa e "id"
      let status ← str pa e "status"
      if !#["assumed", "part", "proved", "meaning", "logic"].contains status then throw (inputMalformed pa "status")
      let eas ← strings pa e "ours"
      let ws ← strings pa e "witness"
      if (valFieldStr? e "excluded").isNone || (valFieldStr? e "corrected").isNone then throw (inputMalformed pa "missing excluded/corrected strings")
      let ex := (valFieldStr? e "excluded").getD ""
      if !ex.isEmpty then excludedEntries := excludedEntries.push id
      if status == "proved" || status == "part" then
        if ws.isEmpty || ws.any (fun w => ( !witnesses.contains w && !envTheorems.contains w) || axes.any (fun (n, _) => n.replace "Elements." "" == w.replace "Elements." "")) then
          fs := fs.push (finding "proved_no_witness" [entryAnchor id])
      -- Every name an assumed or part entry gives is an axiom of the lock, and one with `excluded` not `all` gives at
      -- least one (S5 b04 F1): with `ours = []` it would contribute to Table B's Assumed or Part column and the
      -- "In short" assumed figure while none of ours assumes it.
      if (status == "assumed" || status == "part") &&
          ((ex != "all" && eas.isEmpty) || eas.any (fun n => !axes.any (·.1 == n))) then
        fs := fs.push (finding "assumed_not_locked" [entryAnchor id])
      -- A whole exclusion (`excluded = "all"`) is no part, meaning or logic and names none of ours (AXD-1, Astra,
      -- round 1); an assumed or proved placeholder with `ours = []` enters neither the Assumed nor Proved coverage
      -- column (only `Entries`). An entry with a named excluded part counts where the rest of it stands, and its `ours`
      -- name the axioms that assume that rest (AXD-H1: Diagram-angle 1's other half, `Tacit.same_ray_of_angle_eq_zero`).
      if ex == "all" && (status == "part" || status == "meaning" || status == "logic" || !eas.isEmpty) then
        fs := fs.push (finding "excluded_as_covered" [entryAnchor id])
    -- Each excluded id is in SYSTEM-E's set and is an entry with `excluded` text, both; the page names it by one of
    -- its italic labels (`namedInItalics`); the evidence is the bound file.
    for id in (excluded ++ excludedEntries).toList.eraseDups do
      if !excluded.contains id || !excludedEntries.contains id || !(namedInItalics page id) || Base.Sha256.digest evText.toUTF8 != ev[1]! then
        fs := fs.push (finding "excluded" [entryAnchor id])
    let tableA ← mdTable page "**Table A:"
    let tableB ← mdTable page "**Table B:"
    if tableA.any (·.size != 3) || tableB.any (·.size != 7) then throw (inputMalformed "AXIOMS.md" "table columns")
    let oursNames ← ours.mapM fun o => str pa o "name"
    for name in (axes.map (·.1) ++ oursNames ++ tableA.map (fun r => r[0]!)).toList.eraseDups do
      let row := tableA.filter (fun r => r[0]! == name)
      let os := ours.filter (fun r => valFieldStr? r "name" == some name)
      if !axes.any (·.1 == name) || row.size != 1 || os.size != 1 then fs := fs.push (finding "table_a" [declAnchor name])
      else
        if row[0]![1]! != (← str pa os[0]! "system_e") || row[0]![2]! != (← str pa os[0]! "stands") then fs := fs.push (finding "table_a" [declAnchor name])
        if row[0]![2]! == "the same" && excluded.any (containsSub row[0]![1]!) then fs := fs.push (finding "excluded_as_covered" [declAnchor name])
    let groups := ((rules.map (·.2)).toList.eraseDups.toArray).push "All"
    if !unique (tableB.map (fun r => r[0]!)) then throw (inputMalformed "AXIOMS.md" "duplicate Table B groups")
    for group in groups do
      let ids := (rules.filter (fun (_, g) => group == "All" || g == group)).map (·.1)
      let expected := counts (entries.filter (fun e => ids.contains ((valFieldStr? e "id").getD "")))
      let row? := tableB.find? (fun r => r[0]! == group)
      if row?.isNone || (row?.getD #[] |>.extract 1 7 |>.map String.toNat?) != expected.map some then
        fs := fs.push (finding "table_b" [if (anchorForm? group).isSome then group else hashAnchor group])
    for row in tableB do
      if !groups.contains row[0]! then fs := fs.push (finding "table_b" [if (anchorForm? row[0]!).isSome then row[0]! else hashAnchor row[0]!])
    let some summary := takeSection page "**In short.**" "\n\n" | throw (inputMalformed "AXIOMS.md" "summary")
    let nums := (summary.splitOn " " |>.filterMap fun s => (s.replace "," "" |>.replace "." "").toNat?).toArray
    let c := counts entries
    let assumed := c[1]! + c[2]!
    let usedOurs := (entries.flatMap fun e => ((valField? e "ours" >>= valList?).getD #[]).filterMap valStr?).toList.eraseDups.length
    let expectedNums := #[c[0]!, c[3]!, c[4]!, c[5]!, assumed, usedOurs, axes.size]
    let labels := #["entries", "theorems", "meaning", "logic", "assumed", "ours", "total"]
    for i in [:expectedNums.size] do
      if nums[i]? != some expectedNums[i]! then fs := fs.push (finding "summary" [labels[i]!])
    let mut validRead := false
    let mut wrongSections := #[]
    for r in receipts do
      let rid ← str readsAnchor r "paper"
      let rv ← str readsAnchor r "version"
      let readSection ← str readsAnchor r "section"
      let _ ← str readsAnchor r "reader"
      let report ← str readsAnchor r "report"
      let sha ← str readsAnchor r "report_sha256"
      let reviewedTime ← str readsAnchor r "read_at"
      if !canonical report || !isHexLower64 sha || (parseRfc3339 reviewedTime).isNone then throw (inputMalformed readsAnchor "receipt")
      let text ← ExceptT.mk (readEvidence inp report)
      if rid == paperId && rv == version && readSection == "4.2" && Base.Sha256.digest text.toUTF8 == sha then validRead := true
      else wrongSections := wrongSections.push readSection
    for token in tokens do
      if containsSub page token && !validRead then
        if wrongSections.isEmpty then fs := fs.push (finding "pi1_without_read" [if (anchorForm? token).isSome then token else hashAnchor token])
        else for sec in wrongSections do fs := fs.push (finding "pi1_wrong_section" [hashAnchor sec])
    return CoreOut.ofFindings fs
  match ← result.run with
  | .error e => return red e
  | .ok out => return out

structure Facts where
  work : System.FilePath
  modules : Array String
  buildOk : Bool
  buildTimedOut : Bool
  kernel : IO ChainKernelState

def leanCore (inp : CoreIn) (f : Facts) : IO CoreOut := do
  -- The file-only pass already handles every prerequisite and every witness in generated facts.
  let initial ← systemCore inp
  if !initial.findings.any (·.key.startsWith "proved_no_witness:") then return initial
  if f.buildTimedOut then return initial ++ CoreOut.ofTimeout "build" "System E witness build timed out"
  if !f.buildOk then return initial
  let map ← match ← policyToml inp "system-e-map.toml" with
    | .error e => return red e
    | .ok m => pure m
  let entries := (valField? map "entry" >>= valList?).getD #[]
  let names := (entries.flatMap fun e => ((valField? e "witness" >>= valList?).getD #[]).filterMap valStr?).toList.eraseDups.toArray
  if names.isEmpty then return initial
  let ks ← f.kernel
  if ks.outcomes.isEmpty then
    return initial ++ red (finding "probe_unavailable" ["probe"] "kernel step returned no roots")
  let mut timeout : CoreOut := {}
  let mut kernelFailed := false
  for (_, outcome) in ks.outcomes.toList do
    match outcome with
    | .pass => pure ()
    | .fail _ => kernelFailed := true
    | .timeout step msg => timeout := timeout ++ CoreOut.ofTimeout step msg
  if !timeout.timeouts.isEmpty then return initial ++ timeout
  if kernelFailed then return initial
  let rows ← match ← probeDeclarations inp f.work "A36" f.modules names true with
    | .error out => return initial ++ out
    | .ok rows => pure rows
  let theoremNames := rows.filterMap fun r =>
    if valField? r "theorem" == some (.bool true) then valFieldStr? r "name" else none
  systemCore inp (Std.HashSet.ofList theoremNames.toList)

def control : Control := {
  id := "A-36", family := "axioms", scope := "book", control := "Source-bound System E inventory and bound axiom glosses",
  redWhen := "System E tables or axiom names, glosses and first uses differ", upstream := "foundations, facts, reviewed policy", release := "v1"
  -- RELGATE U8: C-77 is merged into A-36's own registry row (merged_from), no registry row of its own,
  -- so not a fold: X10 refuses a claimed fold that is no registry row (fold_unbound).
  edges := #[
    { id := "axioms_doc_system_e", fromPats := #["foundations", "facts", "policy", "evidence", "overlaps", "companions", "proof:u"], toPat := "axioms-doc", check := "axioms_doc_system_e", status := .built, order := 1210 },
    { id := "axioms_doc_check", fromPats := #["foundations", "facts", "policy"], toPat := "axioms-doc", check := "axioms_doc_check", status := .built, order := 280 }]
  routes := #[
    { check := "axioms_doc_system_e", clean := "testdata/chain/A-36/clean", plant := "testdata/chain/A-36/plant-table-b", target := "axioms-doc", key := "table_b:All" },
    { check := "axioms_doc_check", clean := "testdata/chain/A-36/clean", plant := "testdata/chain/A-36/plant-s1-gloss-stale", target := "axioms-doc", key := "s1_gloss_stale:Postulate2" }]
  plants := #[
    { check := "axioms_doc_check", fixture := "testdata/chain/A-36/plant-s1-prose-total", target := "axioms-doc", key := "s1_total" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-env-axiom", target := "axioms-doc", key := "proved_no_witness:Points_4" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-input-unreadable", target := "axioms-doc", key := "input_unreadable:AXIOMS.md" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-excluded-covered", target := "axioms-doc", key := "proved_no_witness:Metric_9" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-pi1-section", target := "axioms-doc", key := "pi1_wrong_section:he979952da01e" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-no-map", target := "axioms-doc", key := "input_missing:policy/system-e-map.toml" },
    { check := "axioms_doc_check", fixture := "testdata/chain/A-36/plant-s1-first-use", target := "axioms-doc", key := "s1_first_use:Postulate1" },
    { check := "axioms_doc_check", fixture := "testdata/chain/A-36/plant-s1-name-missing", target := "axioms-doc", key := "s1_name_missing:Postulate2" },
    { check := "axioms_doc_check", fixture := "testdata/chain/A-36/plant-no-facts", target := "axioms-doc", key := "input_missing:facts.json" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-policy-reordered", target := "axioms-doc", key := "table_b:All" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-assumed-unnamed", target := "axioms-doc", key := "assumed_not_locked:Lines_and_circles_1" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-excluded-all-covered", target := "axioms-doc", key := "excluded_as_covered:Metric_9" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-all-counted-part", target := "axioms-doc", key := "excluded_as_covered:Metric_9" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-all-counted-meaning", target := "axioms-doc", key := "excluded_as_covered:Metric_9" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-all-counted-logic", target := "axioms-doc", key := "excluded_as_covered:Metric_9" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-not-named", target := "axioms-doc", key := "excluded:Metric_9" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-bold-not-italic", target := "axioms-doc", key := "excluded:Metric_9" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-label-not-exact", target := "axioms-doc", key := "excluded:Metric_9" },
    { check := "axioms_doc_system_e", fixture := "testdata/chain/A-36/plant-label-suffix", target := "axioms-doc", key := "excluded:Metric_9" }
  ]
  inputs := #["AXIOMS.md", "facts.json", "Certificate/axioms.lock", "--policy:system-e-rules.tsv", "--policy:system-e-map.toml", "--policy:paper-reads.toml", "--evidence:system-e", "--policy:SYSTEM-E.toml", "--policy:AXIOMS-GLOSS.toml"]
  causes := #["s1_name_missing", "s1_name_extra", "s1_name_twice", "s1_group", "s1_group_count", "s1_total", "s1_first_use", "s1_degree", "s1_dagger", "s1_gloss_unbound", "s1_gloss_stale", "rules_digest", "entry_set", "proved_no_witness", "assumed_not_locked", "table_a", "table_b", "summary", "excluded", "excluded_as_covered", "pi1_without_read", "pi1_wrong_section", "probe_unavailable"]
  cores := #[("axioms_doc_check", .global s1Core)]
}
end V1.Controls.A36

/-! ## Adapter -/
namespace V1.Controls.A36
private def facts (ctx : V1.Chain.ChainCtx) : Facts :=
  { work := ctx.work, modules := ctx.builtModules, buildOk := ctx.buildOk, buildTimedOut := ctx.buildTimedOut,
    kernel := V1.Chain.ensureKernelChecked ctx }
def checks : Array (String × V1.Chain.EdgeCheckFn) := #[("axioms_doc_system_e", leanGlobalAdapter leanCore facts)]
end V1.Controls.A36
