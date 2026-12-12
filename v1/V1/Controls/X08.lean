import V1.Controls.X07

/-! X08 hosts A-84 and B-39. C-15 is folded here as retired (R610, 24 Nov 2026: "Retire the separate
    structural-inventory requirement, since the checker's red list already holds it"): no edge, no check.
    All inputs are immutable files. -/
namespace V1.Controls.X08
open V1 V1.Chain V1.Controls V1.Controls.X07

structure LedgerRow where
  id : String
  unit : String
  family : String
  sha : String
  kind : String
  cites : Array String
  state : String
  closedBy : String
  closing : Array String
  ruling : String
  basis : String
  file : String
  words : String
  place : String
  deriving Inhabited, Repr

def splitSet (s : String) : Array String := if s == "-" then #[] else (s.splitOn ";").toArray

/-- A tree file an evidence row may name (a FIXED file, a register's `fixed_evidence.file`, a settlement's bound
    file): canonical, and never under `.v1-inputs/`, the fixture packet, which is not part of the judged tree (S5
    wave 2, X08 hole 8). -/
def treeRel (s : String) : Bool := canonicalRel s && (s.splitOn "/").headD "" != ".v1-inputs"

/-- A tree file, read from the tree's real path (S5 wave 2, X08 hole 10): `X07.readSafe` refuses a symlink anywhere
    in its root's own path, while `CoreIn.load` accepts a tree reached through an alias (`/tmp`, a linked home), as
    `Core.readOutside` accepts an outside root. Below the root every symlink is still refused. -/
def treeFile (inp : CoreIn) (rel : String) : CheckM String := .mk do
  let real ← try IO.FS.realPath inp.tree catch _ => return .error (inputUnreadable "tree/files" "cannot resolve the tree root")
  readSafe real rel rel

def ledgerHeader : Array String := #["id", "unit", "family", "read_sha256", "kind", "cites", "state", "closed_by", "closing_change", "ruling", "basis", "file", "words", "place"]

def loadFindingsLedger (inp : CoreIn) : CheckM (Array LedgerRow) := do
  let a := "evidence/reads/FINDINGS.tsv"
  let rows ← tsv a (← evidence inp "reads/FINDINGS.tsv") ledgerHeader
  let mut out := #[]
  let mut seen := #[]
  for r in rows do
    let state := r[6]!.toLower
    require (atom r[0]! && isUnitId r[1]! && #["claude", "astra", "carbon"].contains r[2]! &&
      (isHexLower64 r[3]! || r[2]! == "carbon" && r[3]! == "-")) a "invalid ledger identity"
    require (#["material", "minor", "supply", "carbon", "veto:A", "veto:B", "veto:C", "veto:D", "veto:E"].contains r[4]!) a "invalid finding kind"
    require (r[4]! != "carbon" || r[2]! == "carbon") a "unclassified Carbon kind belongs only to Carbon triage"
    require (r[7]! == "-" || isHexLower64 r[7]!) a "invalid closing answer digest"
    -- S5 wave 2, X08 hole 3: a Carbon finding is not read-bound, so its identity has no read digest: one state each.
    let identity := if r[2]! == "carbon" then String.intercalate ":" [r[0]!, r[1]!, r[2]!]
      else String.intercalate ":" [r[0]!, r[1]!, r[2]!, r[3]!]
    require (!seen.contains identity) a "duplicate ledger identity"
    seen := seen.push identity
    let cites := splitSet r[5]!
    let closing := splitSet r[8]!
    require (unique cites && unique closing) a "duplicate cited key"
    out := out.push {
      id := r[0]!, unit := r[1]!, family := r[2]!, sha := r[3]!, kind := r[4]!, cites := cites
      state := state, closedBy := r[7]!, closing := closing, ruling := r[9]!, basis := r[10]!, file := r[11]!, words := r[12]!, place := r[13]! }
  return out

def readset (a txt : String) : Except Finding (Std.HashMap String String) := do
  let ls := (txt.splitOn "\n").toArray.filter (fun ln => !(trimStr ln).isEmpty)
  if ls.isEmpty then throw (inputEmpty a "empty read set")
  let mut m := {}
  for ln in ls do
    let [sha, key] := ln.trimAsciiStart.toString.splitOn "  " | malformed a "read-set row must be digest, two spaces, key"
    let validKey := !key.isEmpty && !key.startsWith " " && !key.endsWith " " &&
      key.toList.all (fun c => !Base.Unicode.isspace c.toNat || c == ' ') &&
      (key.splitOn "  ").length == 1 && !((key.splitOn ":").headD key).contains ' '
    require ((isHexLower64 sha || sha == "absent") && validKey && !m.contains key) a "invalid or duplicate read-set key"
    m := m.insert key sha
  return m

structure Current where
  gate : Gate
  sha : String
  rs : Std.HashMap String String
  deriving Inhabited

def current (inp : CoreIn) (u family : String) : CheckM Current := do
  let rel := s!"reads/gates/{family}/{u}"
  let gate ← parseGate s!"evidence/{rel}.json" (← evidence inp s!"{rel}.json")
  require (gate.unit == u) s!"evidence/{rel}.json" "gate unit mismatch"
  let sha := trimStr (← evidence inp s!"{rel}.answer.sha256")
  require (isHexLower64 sha) s!"evidence/{rel}.answer.sha256" "invalid answer digest"
  let rr := s!"reads/read-sets/{u}.txt"
  let rs ← readset s!"evidence/{rr}" (← evidence inp rr)
  return { gate, sha, rs }

structure Settlement where
  unit : String
  family : String
  sha : String
  item : String
  ground : String
  pattern : String
  ruling : String
  words : String
  bound : Array (String × String)
  deriving Inhabited

def settlements (inp : CoreIn) : CheckM (Array Settlement) := do
  let rel := "reads/settled/OWNER-SETTLED.tsv"
  -- This one absent file means exactly the empty set of settlements, as the spec permits.
  let a := s!"evidence/{rel}"
  -- Inspect the path before granting that exception: a dangling symlink is unreadable, not absent.
  let result ← liftM (evidence inp rel).run
  let txt ← match result with
    | .ok txt => pure txt
    | .error f =>
      if f.key == s!"input_missing:{a}" then return #[]
      else throw f
  let rows ← tsv a txt #["unit", "family", "read", "item", "ground", "match", "ruling", "words", "bound"] true
  let mut out := #[]
  let mut seen := #[]
  for r in rows do
    require (isUnitId r[0]! && #["claude", "astra", "both"].contains r[1]!) a "invalid settlement unit/family"
    let [folder, sha] := r[2]!.splitOn "@" | throw (inputMalformed a "read must be folder@sha256")
    require (!folder.isEmpty && isHexLower64 sha && atom r[6]!) a "invalid settlement read/ruling"
    -- `*` is a rule's every-item pattern (`matchItem`), never a settlement item: a pattern and an item cannot be
    -- confused (x08-scope, R474.3, R534.1).
    require (r[3]! != "*" && (r[3]!.startsWith "veto " || r[3]! == "supply" || atom r[3]!)) a "invalid settlement item"
    require (!(trimStr r[4]!).isEmpty && !(trimStr r[7]!).isEmpty) a "empty settlement basis/words"
    let identity := String.intercalate ":" [r[0]!, r[1]!, sha, r[3]!, r[6]!]
    require (!seen.contains identity) a "duplicate settlement row"
    seen := seen.push identity
    match Base.Regex.compile (Base.str r[5]!) with
    | .error _ => throw (inputMalformed a "invalid settlement regex")
    | .ok _ => pure ()
    let mut bound := #[]
    for b in splitSet r[8]! do
      let [path, digest] := b.splitOn "=" | throw (inputMalformed a "bound must be path=sha256")
      require (treeRel path && isHexLower64 digest && !(bound.any (·.1 == path))) a "invalid or duplicate bound file"
      bound := bound.push (path, digest)
    out := out.push { unit := r[0]!, family := r[1]!, sha, item := r[3]!, ground := r[4]!, pattern := r[5]!, ruling := r[6]!, words := r[7]!, bound }
  return out

private def rules (inp : CoreIn) : CheckM Base.Value := do
  let a := "policy/SETTLEMENT-RULES.toml"
  let d ← toml a (← policy inp "SETTLEMENT-RULES.toml")
  let us ← tables a d "unbound"
  let fs ← tables a d "forbidden"
  let ls ← tables a d "limited"
  -- S5 wave 2, X08 hole 9: the ruled settlement rules are never vacuous; a table emptied away is an empty input.
  if us.isEmpty || fs.isEmpty || ls.isEmpty then
    throw (inputEmpty a "settlement rules need their unbound, forbidden and limited rows")
  for u in us do
    let unit ← field a u "unit"
    let rs ← stringList a u "rulings"
    require (isUnitId unit && !rs.isEmpty && unique rs && rs.all atom) a "invalid unbound policy"
    -- R474.3: an optional `items` (patterns, as `matchItem` reads them) names the settlements the row leaves unbound;
    -- absent, the row binds every item of the unit under its rulings (the rule before x08-scope).
    if (valField? u "items").isSome then
      let its ← stringList a u "items"
      require (!its.isEmpty && unique its && its.all (!·.isEmpty)) a "invalid unbound items"
  for f in fs do
    let units ← stringList a f "units"
    let items ← stringList a f "items"
    let _ ← field a f "ruling"
    let after ← field a f "after"
    require (!units.isEmpty && units.all isUnitId && !items.isEmpty && (parseRfc3339 after).isSome) a "invalid forbidden policy"
  for l in ls do
    let _ ← field a l "ruling"
    let units ← stringList a l "units"
    let family ← field a l "family"
    let _ ← field a l "item"
    let st ← field a l "status"
    require (!units.isEmpty && units.all isUnitId && #["claude", "astra"].contains family && #["in-force", "superseded"].contains st) a "invalid limited policy"
  return d

/-- A rule's item pattern against a settlement's item: `*` matches every item (R534.1: no by-name settlement at all,
    a finding's own id included), `veto:*` every veto, any other pattern its exact item. -/
private def matchItem (pat item : String) : Bool :=
  pat == "*" || pat == item || pat == "veto:*" && item.startsWith "veto "

private def itemKey (item : String) : String := hashAnchor item

private def settlementGrant (auth : AuthorityTable) (s : Settlement) (sha : String) : Bool :=
  !(auth.grants s!"settle:{s.ruling}:{s.unit}:{String.ofList (sha.toList.take 16)}").isEmpty

private def historicalSettlementGrant (auth : AuthorityTable) (s : Settlement) (sha : String) : Bool :=
  let grant := s!"settle:{s.ruling}:{s.unit}:{String.ofList (sha.toList.take 16)}"
  auth.rows.any fun r => auth.evalAt?.any (r.atInstant.le ·) && r.grants.contains grant

private def authority (inp : CoreIn) : CheckM AuthorityTable := do
  -- The frozen authority reader owns parsing and eligibility. This preflight only strengthens its
  -- missing/empty/nonregular/UTF-8 diagnostics to the shared input-file contract.
  let _ ← policy inp "AUTHORITY.toml"
  ExceptT.mk inp.authority

/-- A settlement's bound path, inspected before the installed replay opens it (S5 wave 2, X08 hole 5): the replay's
    `checkBoundFiles` checks only the last component and reads through a linked folder, for every candidate row,
    historical ones included. Every component below the tree's real path must be a folder, the last a regular file;
    an absent file is left to the replay and to this control's own `treeFile` (a mismatch, or `input_missing`). -/
private def boundPathSafe (tree : System.FilePath) (rel : String) : IO (Except Finding Unit) := do
  try
    let mut p ← IO.FS.realPath tree
    let parts := (rel.splitOn "/").toArray
    for i in [:parts.size] do
      p := p / parts[i]!
      let m ← try p.symlinkMetadata catch e =>
        match e with
        | .noFileOrDirectory .. => return .ok ()
        | _ => return .error (inputUnreadable rel s!"cannot inspect {rel}")
      if m.type == .symlink || (i + 1 < parts.size && m.type != .dir) || (i + 1 == parts.size && m.type != .file) then
        return .error (inputUnreadable rel "symlink or non-regular entry on a bound path")
    return .ok ()
  catch _ => return .error (inputUnreadable rel s!"cannot inspect {rel}")

def closureCore (inp : CoreIn) (u : BookIUnit) : IO CoreOut := finish do
  let auth ← authority inp
  let ruleDoc ← rules inp
  let ledger ← loadFindingsLedger inp
  let settled ← settlements inp
  let mut fs := #[]
  for family in #["claude", "astra"] do
    let cur ← current inp u.short family
    -- S5 wave 2, X08 hole 5: every bound path the replay may open for this unit and family, before it runs.
    for s in settled.filter (fun s => s.unit == u.short && (s.family == family || s.family == "both")) do
      for (path, _) in s.bound do
        let _ ← ExceptT.mk (boundPathSafe inp.tree path)
    let originalProblems ← gateSettlementProblems inp u.short family cur.gate.verdict
    let historyRel := s!"reads/history/{family}/{u.short}"
    let paths ← listFiles inp historyRel
    let blocks := paths.filter (·.endsWith ".json")
    if blocks.isEmpty then throw (inputEmpty s!"evidence/{historyRel}" "no archived read; archive completeness cannot be established")
    for path in paths do
      require (path.endsWith ".json" || path.endsWith ".readset.txt") s!"evidence/{historyRel}" "unexpected archive member"
      if path.endsWith ".readset.txt" then
        let blockPath := String.ofList (path.toList.take (path.length - 12)) ++ ".json"
        require (blocks.contains blockPath) s!"evidence/{path}" "read set has no corresponding archived gate"
    for r in ledger.filter (fun r => r.unit == u.short && r.family == family && r.sha != cur.sha) do
      let path := s!"{historyRel}/{r.sha}.json"
      if !blocks.contains path then
        throw (inputMissing s!"evidence/{path}" "ledger names an earlier read absent from the archive")
    -- S5 wave 2, X08 hole 2: every archived finding, so a CLOSED row can be checked to name one.
    let mut archivedFindings : Array (String × String) := #[]
    for path in blocks do
      let name := (System.FilePath.mk path).fileName.getD ""
      let sha := String.ofList (name.toList.take (name.length - 5))
      require (isHexLower64 sha && sha != cur.sha) s!"evidence/{path}" "invalid or current history answer digest"
      let old ← parseGate s!"evidence/{path}" (← evidence inp path)
      require (old.unit == u.short) s!"evidence/{path}" "history unit mismatch"
      let rsPath := String.ofList (path.toList.take (path.length - 5)) ++ ".readset.txt"
      let oldRs ← readset s!"evidence/{rsPath}" (← evidence inp rsPath)
      for (id, kind) in old.raw do
        archivedFindings := archivedFindings.push (sha, id)
        let lr := ledger.filter fun r => r.unit == u.short && r.family == family && r.sha == sha && r.id == id
        if lr.isEmpty then
          fs := fs.push (finding "unledgered" [family, hashAnchor sha, itemAnchor id] "archived finding is absent from ledger")
        else
          let r := lr[0]!
          -- S5 wave 2, X08 hole 2: an archived finding's ledger class is its raw class (a bare veto id is some veto),
          -- as for the current read; a material finding is never relabelled minor in history.
          require (if kind == "veto" then r.kind.startsWith "veto:" else r.kind == kind) "evidence/reads/FINDINGS.tsv"
            "ledger class differs from archived raw finding"
          if r.state == "closed" || !(cur.gate.raw.any (·.1 == id)) then
            if !isHexLower64 r.closedBy || r.closedBy == sha ||
                (r.closedBy == cur.sha && cur.gate.raw.any (·.1 == id)) then
              fs := fs.push (finding "closed_without_change" [itemAnchor id] "finding has no distinct closing answer on which it disappeared")
              continue
            let (closingGate, closingRs) ← if r.closedBy == cur.sha then pure (cur.gate, cur.rs) else do
              let closingPath := s!"{historyRel}/{r.closedBy}.json"
              let closingGate ← parseGate s!"evidence/{closingPath}" (← evidence inp closingPath)
              require (closingGate.unit == u.short) s!"evidence/{closingPath}" "history unit mismatch"
              let rsRel := s!"{historyRel}/{r.closedBy}.readset.txt"
              let rs ← readset s!"evidence/{rsRel}" (← evidence inp rsRel)
              pure (closingGate, rs)
            -- A closing read that still makes the finding did not close it (a red of this finding, not of the ledger).
            if closingGate.raw.any (·.1 == id) then
              fs := fs.push (finding "closed_without_change" [itemAnchor id] "closing read still makes the finding")
              continue
            -- GATE-v2 (R621): untested is not passed. A veto finding that vanished on a read which did not test that
            -- veto was not closed by that read. A bare veto id takes its letter from its ledger row (X08 hole 2).
            let vetoKind := if kind.startsWith "veto:" then kind else r.kind
            if vetoKind.startsWith "veto:" && closingGate.untested.contains (vetoKind.replace "veto:" "") then
              fs := fs.push (finding "closed_untested" [itemAnchor id] "the closing read did not test this veto (tested: false)")
              continue
            -- S5 wave 2, X08 hole 7: the closing value is a present digest; a cited input deleted (`absent`) on the
            -- closing read is not a change that closes a finding.
            let changed := !r.closing.isEmpty && r.closing.all (fun key => r.cites.contains key &&
              (oldRs[key]?).isSome && (closingRs[key]?).any isHexLower64 && oldRs[key]? != closingRs[key]?)
            if !changed then
              fs := fs.push (finding "closed_without_change" [itemAnchor id] "vanished finding lacks a cited upstream change bound to its closing answer")
    for r in ledger.filter (fun r => r.unit == u.short && r.family == family && r.state == "closed") do
      let path := s!"{historyRel}/{r.sha}.json"
      if !blocks.contains path || !archivedFindings.contains (r.sha, r.id) || r.closedBy == r.sha || !isHexLower64 r.closedBy ||
          (r.closedBy != cur.sha && !blocks.contains s!"{historyRel}/{r.closedBy}.json") then
        fs := fs.push (finding "closed_without_change" [itemAnchor r.id] "closure does not name an archived finding that disappeared on this answer")
    for s in settled.filter (fun s => s.unit == u.short && (s.family == family || s.family == "both")) do
      let item := itemKey s.item
      let relied := if s.item.startsWith "veto " then cur.gate.vetoes.contains (s.item.replace "veto " "")
        else cur.gate.raw.any (fun (id,k) => k == "supply" && (s.item == "supply" || s.item == id))
      let hasCurrentBinding := settled.any fun t => t.unit == s.unit &&
        (t.family == family || t.family == "both") && t.item == s.item && t.sha == cur.sha
      if s.sha != cur.sha && relied && !hasCurrentBinding then
        fs := fs.push (finding "settlement_reused" [itemAnchor s.ruling, item] "current gate relies on a settlement of another answer")
      if s.sha == cur.sha && !settlementGrant auth s cur.sha then
        fs := fs.push (finding "unauthorized_rebind" [itemAnchor s.ruling, item] "owner grant does not bind this exact answer")
      let repeats := settled.any fun t => t.unit == s.unit && t.family == s.family && t.ruling == s.ruling && t.item == s.item && t.sha != s.sha
      if repeats && s.sha == cur.sha && !settlementGrant auth s cur.sha then
        fs := fs.push (finding "repeated_settlement" [itemAnchor s.ruling, item] "repeated ruling has no grant for the current answer")
      for un in ← tables "policy/SETTLEMENT-RULES.toml" ruleDoc "unbound" do
        let rs ← stringList "policy/SETTLEMENT-RULES.toml" un "rulings"
        -- R474.3: a row with `items` unbinds only the settlements whose item one of them matches; without, every item.
        let its? ← (valField? un "items").mapM fun _ => stringList "policy/SETTLEMENT-RULES.toml" un "items"
        let named := its?.all (·.any (matchItem · s.item))
        if valFieldStr? un "unit" == some u.short && rs.contains s.ruling && named && s.sha == cur.sha then
          fs := fs.push (finding "unbound_settlement" [itemAnchor s.ruling] "this ruling was explicitly left unbound")
      for f in ← tables "policy/SETTLEMENT-RULES.toml" ruleDoc "forbidden" do
        let us ← stringList "policy/SETTLEMENT-RULES.toml" f "units"
        let its ← stringList "policy/SETTLEMENT-RULES.toml" f "items"
        let after ← field "policy/SETTLEMENT-RULES.toml" f "after"
        let ruling ← field "policy/SETTLEMENT-RULES.toml" f "ruling"
        let afterT := (parseRfc3339 after).get!
        let grant := s!"settle:{s.ruling}:{s.unit}:{String.ofList (s.sha.toList.take 16)}"
        -- S5 wave 2, X08 hole 1: a historical row's binding act is the recorded ruling that granted it (at or before
        -- the evaluation time), whatever has since superseded or retired it; only the current answer's binding must
        -- still be eligible now. Retiring an old grant never makes its lawful history forbidden.
        let acts := auth.rows.filter (fun r => auth.evalAt?.any (r.atInstant.le ·) && r.grants.contains grant &&
          (s.sha != cur.sha || (r.status == "in-force" && (auth.grants grant).contains r.id)))
        -- The grant's ruling time records the binding act, not the evaluation clock. Unknown acts
        -- are already unauthorized; a potentially forbidden unknown act is conservatively red too.
        let afterAct := acts.any (fun r => afterT.le r.atInstant) ||
          acts.isEmpty && auth.evalAt?.any (afterT.le ·)
        if us.contains u.short && its.any (matchItem · s.item) && afterAct then
          fs := fs.push (finding "forbidden" [itemAnchor ruling, item] "settlement's eligible binding act is after the prohibition, including historical rows")
      for l in ← tables "policy/SETTLEMENT-RULES.toml" ruleDoc "limited" do
        let us ← stringList "policy/SETTLEMENT-RULES.toml" l "units"
        -- S5 wave 2, X08 hole 1: a superseded limited ruling ends future use (the current answer, or a current
        -- reliance), never the history recorded under it while it stood; scope (unit, family, item) binds always.
        if valFieldStr? l "ruling" == some s.ruling &&
          ((valFieldStr? l "status" == some "superseded" && (s.sha == cur.sha || (relied && !hasCurrentBinding))) || !us.contains u.short ||
            valFieldStr? l "family" != some family || valFieldStr? l "item" != some s.item) then
          fs := fs.push (finding "out_of_scope" [itemAnchor s.ruling] "settlement exceeds or outlives its limited ruling")
      if s.sha == cur.sha && relied then
        if originalProblems.any (fun p => containsSub p "(settlement rejected:" &&
            (if s.item.startsWith "veto " then containsSub p s!": unsettled {s.item} "
             else if s.item == "supply" then containsSub p ": unsettled supply "
             else containsSub p s!": unsettled supply {s.item} ")) then
          fs := fs.push (finding "settlement_mismatch" [itemAnchor s.ruling, item] "installed gate reader rejected the settlement's full evidence pattern or binding")
        let rx ← match Base.Regex.compile (Base.str s.pattern) with
          | .ok rx => pure rx
          | .error _ => throw (inputMalformed "evidence/reads/settled/OWNER-SETTLED.tsv" "invalid regex")
        let letter := s.item.replace "veto " ""
        let ev := (valField? cur.gate.doc "vetoes" >>= fun v => valField? v letter >>= fun v => valFieldStr? v "evidence").getD ""
        if s.item.startsWith "veto " && (Base.Regex.search rx (Base.str ev)).isNone then
          fs := fs.push (finding "settlement_mismatch" [itemAnchor s.ruling, item] "settlement pattern does not match current evidence")
        -- S5 wave 2, X08 hole 4: a supply that blocks scoring (`blocks_score: true`, GATE-v2) is a blocking raw finding
        -- the installed replay does not see (it reads only a string `blocks`); its settlement's pattern is checked here,
        -- on the replay's own supply text (`id need for blocks`, `score` for a score block).
        if !s.item.startsWith "veto " then
          let gateAnchor := s!"evidence/reads/gates/{family}/{u.short}.json"
          for sup in ← tables gateAnchor cur.gate.doc "supply" do
            let sid ← field gateAnchor sup "id"
            if valField? sup "blocks_score" == some (.bool true) && valFieldStr? sup "blocks" == none &&
                (s.item == "supply" || s.item == sid) then
              let supText := s!"{sid} {← field gateAnchor sup "need"} {← field gateAnchor sup "for"} score"
              let f := finding "settlement_mismatch" [itemAnchor s.ruling, item] "settlement pattern does not match current score-blocking supply"
              if (Base.Regex.search rx (Base.str supText)).isNone && !fs.any (·.key == f.key) then fs := fs.push f
        for (path, sha) in s.bound do
          let txt ← treeFile inp path
          if Base.Sha256.digest txt.toUTF8 != sha then
            fs := fs.push (finding "settlement_mismatch" [itemAnchor s.ruling, item, path] "bound upstream file changed")
  return fs

private def hasGrant (auth : AuthorityTable) (r : LedgerRow) (kind : String) : Bool :=
  (auth.grants s!"{kind}:{r.id}").contains r.ruling

def dispositionsCore (inp : CoreIn) (u : BookIUnit) : IO CoreOut := finish do
  let auth ← authority inp
  let ruleDoc ← rules inp
  let ledger ← loadFindingsLedger inp
  let ar := "evidence/reads/AFTER-TAG.tsv"
  let after ← tsv ar (← evidence inp "reads/AFTER-TAG.tsv") #["finding", "place"] true
  require (unique (after.map (·[0]!))) ar "duplicate after-tag finding"
  let cr := "evidence/reads/carbon/TRIAGE.tsv"
  let carbon ← tsv cr (← evidence inp "reads/carbon/TRIAGE.tsv") #["finding", "unit", "what"] true
  require (unique (carbon.map (fun r => r[0]! ++ ":" ++ r[1]!))) cr "duplicate Carbon finding"
  let mut fs := #[]
  let mut currents : Array (String × Current) := #[]
  for family in #["claude", "astra"] do
    let cur ← current inp u.short family
    currents := currents.push (family, cur)
    for (id, kind) in cur.gate.raw do
      let rs := ledger.filter fun r => r.unit == u.short && r.family == family && r.sha == cur.sha && r.id == id
      if rs.isEmpty then fs := fs.push (finding "raw_missing" [family, itemAnchor id] "current raw finding is absent from ledger")
      -- S5 wave 2, X08 hole 3: a bare veto id is still a veto: its ledger class must be some `veto:<letter>`.
      else if (if kind == "veto" then !rs[0]!.kind.startsWith "veto:" else rs[0]!.kind != kind) then
        throw (inputMalformed "evidence/reads/FINDINGS.tsv" "ledger class differs from current raw finding")
  for c in carbon do
    require (isUnitId c[1]!) cr "invalid Carbon unit"
    if c[1]! == u.short && !(ledger.any fun r => r.unit == u.short && r.family == "carbon" && r.id == c[0]!) then
      fs := fs.push (finding "raw_missing" ["carbon", itemAnchor c[0]!] "triaged Carbon finding is absent from ledger")
  for r in ledger.filter (·.unit == u.short) do
    let anchor := itemAnchor r.id
    let cur := (currents.find? (·.1 == r.family)).map (·.2)
    -- The verdict of the read that made this finding (its own `read_sha256`, current or archived), never another's.
    let readNotClear : CheckM Bool := do
      let some c := cur | throw (inputMalformed "evidence/reads/FINDINGS.tsv" "unknown read family")
      if r.sha == c.sha then return c.gate.verdict == "NOT CLEAR"
      let path := s!"reads/history/{r.family}/{u.short}/{r.sha}.json"
      let old ← parseGate s!"evidence/{path}" (← evidence inp path)
      require (old.unit == u.short) s!"evidence/{path}" "history unit mismatch"
      return old.verdict == "NOT CLEAR"
    for f in ← tables "policy/SETTLEMENT-RULES.toml" ruleDoc "forbidden" do
      let us ← stringList "policy/SETTLEMENT-RULES.toml" f "units"
      if us.contains u.short && r.family != "carbon" then
        let some c := cur | throw (inputMalformed "evidence/reads/FINDINGS.tsv" "unknown read family")
        let notClear ← if r.kind.startsWith "veto:" then pure true else readNotClear
        if notClear && (r.state != "fixed" || c.gate.verdict == "NOT CLEAR") then
          fs := fs.push (finding "shortcut" ["R534", anchor] "a NOT CLEAR finding must be FIXED at its cause with the current family read CLEAR; CLOSED is not a substitute")
    -- closureCore proves CLOSED for read-bound rows. Carbon has no such read-bound closure.
    if r.state == "closed" && r.family != "carbon" then continue
    if !#["fixed", "deferred", "held", "non-fault", "settled", "open"].contains r.state ||
        r.state == "open" && r.family != "carbon" then
      fs := fs.push (finding "open" [anchor] "finding has no permitted closed disposition")
    -- S5 wave 2, X08 hole 3: a blank value is as absent as `-`.
    let given := fun (s : String) => !(trimStr s).isEmpty && trimStr s != "-"
    if r.state == "fixed" then
      if !hasGrant auth r "fixed" || !(#[r.basis, r.file, r.words].all given) then
        fs := fs.push (finding "fixed_unbased" [anchor] "FIXED needs its ruling grant, basis, file and corrected words")
      else
        -- S5 wave 2, X08 holes 3 and 8: the named file is a canonical tree path outside `.v1-inputs/`, judged as the
        -- ledger's own input (never a key on the path text itself).
        require (treeRel r.file) "evidence/reads/FINDINGS.tsv" "invalid FIXED file path"
        let txt ← treeFile inp r.file
        if containsSub (wsCollapse txt) (wsCollapse r.words) then
          fs := fs.push (finding "fixed_words_present" [anchor] "corrected words still occur in the named file")
    if r.state == "deferred" then
      -- S5 wave 2, X08 hole 3: the read that made the finding must be CLEAR (its own read, archived or current).
      -- (Carbon triage has no read verdict: a Carbon minor may be deferred, as before.)
      let badDefer ← if r.kind != "minor" then pure true else if r.family == "carbon" then pure false else readNotClear
      if badDefer then
        fs := fs.push (finding "deferred_not_minor" [anchor] "only a minor from a CLEAR read can be deferred")
      if !hasGrant auth r "defer" then fs := fs.push (finding "deferred_unapproved" [anchor] "missing owner defer grant")
      if !given r.place || !(after.any (fun x => x[0]! == r.id && x[1]! == r.place)) then
        fs := fs.push (finding "deferred_unlisted" [anchor] "deferral lacks its exact after-tag place")
    if r.state == "held" || r.state == "non-fault" then
      let kind := if r.state == "held" then "hold" else "nonfault"
      if !hasGrant auth r kind then fs := fs.push (finding "unauthorized" [r.state, anchor] "missing disposition grant")
    if r.family == "carbon" && r.state == "non-fault" then
      fs := fs.push (finding "carbon_not_fault" [anchor] "Carbon findings may remain open but cannot be NON-FAULT")
    if r.state == "settled" then
      let ss ← settlements inp
      -- S5 wave 2, X08 hole 3: settlements bind reads (claude, astra, both); a Carbon row is never settled by one.
      if r.family == "carbon" || !(ss.any fun s => s.unit == r.unit && (s.family == r.family || s.family == "both") &&
          s.sha == r.sha && (s.item.replace " " "_" == r.id ||
            (r.kind == "supply" && s.item == "supply") ||
            (r.kind.startsWith "veto:" && s.item == "veto " ++ r.kind.replace "veto:" "")) &&
          (if cur.any (·.sha == r.sha) then settlementGrant auth s r.sha else historicalSettlementGrant auth s r.sha)) then
        fs := fs.push (finding "unauthorized" ["settled", anchor] "SETTLED lacks its exact read-bound owner settlement")
  return fs

private def referencedBytes (inp : CoreIn) (reference : String) : CheckM (String × String) := do
  let [rel, sha] := reference.splitOn "@" | throw (inputMalformed "evidence/findings/register.toml" "source_ref must be path@sha256")
  require (canonicalRel rel && isHexLower64 sha) "evidence/findings/register.toml" "invalid source reference"
  return (sha, Base.Sha256.digest (← evidence inp rel).toUTF8)

def registerCore (inp : CoreIn) : IO CoreOut := finish do
  let auth ← authority inp
  let a := "evidence/findings/register.toml"
  let b := "policy/DISPOSITIONS.toml"
  let reg ← tables a (← toml a (← evidence inp "findings/register.toml")) "finding"
  if reg.isEmpty then throw (inputEmpty a "no findings register")
  let pol ← toml b (← policy inp "DISPOSITIONS.toml")
  let rosters ← tables b pol "roster"
  let reopened ← tables b pol "reopened"
  let mut fs := #[]
  let mut rosterNames := #[]
  for roster in rosters do
    let name ← field b roster "name"
    let authority ← field b roster "authority"
    let ids ← stringList b roster "ids"
    let ex ← stringList b roster "exclude"
    let state ← field b roster "state"
    let _ ← field b roster "source"
    require (atom name && atom authority && #["accepted", "held", "deferred"].contains state && unique ex) b "invalid roster"
    rosterNames := rosterNames.push name
    if ids.isEmpty then throw (inputEmpty b "roster has no ids")
    let some (.int count) := valField? roster "count" | throw (inputMalformed b "missing roster count")
    let some (.bool _) := valField? roster "after_tag" | throw (inputMalformed b "missing after_tag boolean")
    if !unique ids || count < 0 || ids.size != count.toNat then
      fs := fs.push (finding "roster_size" [itemAnchor name] "roster count differs from distinct ids")
    let grant := s!"disposition:{authority}"
    let retired := auth.rows.any fun r => r.status == "in-force" && auth.evalAt?.any (r.atInstant.le ·) &&
      (r.retires.contains grant || auth.rows.any (fun original => original.grants.contains grant && r.retires.contains original.id))
    -- S5 wave 2, X08 hole 6: a roster still granted by an eligible ruling stands, whatever older grant was retired.
    if (auth.grants grant).isEmpty then
      if retired then fs := fs.push (finding "retired_roster" [itemAnchor name] "in-force ruling retires this roster grant")
      else fs := fs.push (finding "unauthorized" [itemAnchor name] "roster has no eligible disposition grant")
    let source ← field b roster "source"
    for id in ids do
      if !(reg.any fun f => valFieldStr? f "source" == some source && valFieldStr? f "id" == some id && valFieldStr? f "state" == some state) then
        fs := fs.push (finding "roster_missing" [itemAnchor name, itemAnchor id] "rostered identity absent or in another state")
  require (unique rosterNames) b "duplicate roster name"
  -- S5 wave 2, X08 hole 6: each reopening is validated (and its grant judged) once, not once per register row.
  let mut reopenedIds : Array (Array String) := #[]
  for re in reopened do
    let ids ← stringList b re "ids"
    let authority ← field b re "authority"
    require (!ids.isEmpty && unique ids && atom authority) b "invalid reopened roster"
    if (auth.grants s!"disposition:{authority}").isEmpty then
      fs := fs.push (finding "unauthorized" [itemAnchor authority] "reopening has no eligible authority grant")
    for id in ids do
      if !(reg.any fun f => valFieldStr? f "id" == some id ||
          (match valFieldStr? f "source", valFieldStr? f "id" with
           | some s, some fid => s ++ ":" ++ fid == id
           | _, _ => false)) then
        fs := fs.push (finding "roster_missing" [itemAnchor authority, itemAnchor id] "reopened identity absent from register")
    reopenedIds := reopenedIds.push ids
  let mut identities := #[]
  for r in reg do
    let source ← field a r "source"
    let id ← field a r "id"
    let state ← field a r "state"
    let class_ ← field a r "class"
    let sourceClass ← field a r "source_class"
    require (atom source && atom id && #["open", "fixed", "deferred", "accepted", "held", "unfounded"].contains state &&
      #["blocker", "major", "regression", "minor"].contains class_ && #["blocker", "major", "regression", "minor"].contains sourceClass) a "invalid register row"
    let identity := source ++ ":" ++ id
    require (!identities.contains identity) a "duplicate register identity"
    identities := identities.push identity
    let anchors := [itemAnchor source, itemAnchor id]
    let sourceRef ← field a r "source_ref"
    let (wanted, actual) ← referencedBytes inp sourceRef
    if class_ != sourceClass || wanted != actual then fs := fs.push (finding "class_hidden" anchors "source class or source-review digest differs")
    -- S5 wave 2, X08 hole 6: an identity a roster of its source excludes is on no roster of that source.
    let excluded := rosters.any fun x => valFieldStr? x "source" == some source &&
      ((stringList b x "exclude").toOption.getD #[]).contains id
    let matching := rosters.filter fun x => valFieldStr? x "source" == some source &&
      ((stringList b x "ids").toOption.getD #[]).contains id && !((stringList b x "exclude").toOption.getD #[]).contains id
    if #["accepted", "held", "deferred"].contains state &&
      (excluded || !(matching.any fun x => valFieldStr? x "state" == some state && !(auth.grants s!"disposition:{(valFieldStr? x "authority").getD ""}").isEmpty)) then
      fs := fs.push (finding "unauthorized" anchors "finding is on no authorized roster of its source and state")
    if state == "fixed" && matching.any (fun x => #[some "held", some "deferred"].contains (valFieldStr? x "state")) then
      fs := fs.push (finding "held_as_fixed" anchors "held/deferred identity is reported fixed")
    -- S5 wave 2, X08 hole 6: a blank place is no place.
    let after := trimStr ((valFieldStr? r "after_tag_place").getD "")
    if (state == "deferred" || matching.any (fun x => valField? x "after_tag" == some (.bool true))) && (after.isEmpty || after == "-") then
      fs := fs.push (finding "no_after_tag" anchors "missing after-tag batch and position")
    if state == "fixed" then
      if let some fe := valField? r "fixed_evidence" then
        let file ← field a fe "file"
        let gone ← field a fe "gone"
        -- S5 wave 2, X08 holes 6 and 8: the file is a canonical tree path outside `.v1-inputs/`, judged as the
        -- register's own input.
        require (treeRel file) a "invalid fixed_evidence file path"
        require (!(wsCollapse gone).isEmpty) a "empty corrected words"
        let txt ← treeFile inp file
        if containsSub (wsCollapse txt) (wsCollapse gone) then fs := fs.push (finding "fixed_not_gone" anchors "corrected words still occur in release file")
      else fs := fs.push (finding "fixed_not_gone" anchors "fixed finding has no corrected-word evidence")
    if state == "held" && reopenedIds.any (fun ids => ids.contains id || ids.contains identity) then
      fs := fs.push (finding "reopened_held" anchors "reopened identity was left held")
  return fs

private def plant (check name target key : String) : PlantDecl :=
  { check, fixture := s!"testdata/chain/X08/plant-{name}", target, key }

private def unarchivedSha : String := Base.Sha256.digest "unarchived-answer\n".toUTF8

def control : Control := {
  id := "X08", family := "edition", scope := "book"
  control := "Findings close by changed evidence and authorized dispositions"
  redWhen := "reroll closure, reused settlement or invalid disposition"
  upstream := "unit and whole-book reads, findings, policy", release := "all"
  note := "Hosts A-84, B-39. C-15 retired into X08 (R610): the structural inventory is the chain's reds; no structural_fixes edge or check."
  folds := #["A-84", "B-39", "C-15"]
  edges := #[
    -- Review W03 fix 02: `findings:I` is B-39's whole-book node (wholebook:I -> findings:I), downstream of book:I once
    -- X09's book_score merges; on these unit edges it closed clear:u -> book:I -> wholebook:I -> findings:I -> clear:u.
    -- evidence/reads/FINDINGS.tsv (packet node findings:I, INTERFACE part 9) is read here as an unowned input (NOTES).
    { id := "finding_closure", fromPats := #["read:u:claude", "read:u:astra", "readfolder:u", "evidence", "policy", "evaluation", "text:u", "proof:u", "record:u", "page:u", "commentary:u"], toPat := "clear:u", check := "finding_closure", status := .built, order := 610 },
    { id := "finding_dispositions", fromPats := #["read:u:claude", "read:u:astra", "readfolder:u", "evidence", "policy", "evaluation", "text:u", "proof:u", "record:u", "page:u", "commentary:u"], toPat := "clear:u", check := "finding_dispositions", status := .built, order := 620 },
    { id := "findings_dispositions", fromPats := #["wholebook:I", "evidence", "policy", "evaluation", "text:u", "proof:u", "record:u", "page:u", "commentary:u"], toPat := "findings:I", check := "findings_dispositions", status := .built, order := 630 }
  ]
  routes := #[
    { check := "finding_closure", clean := "testdata/chain/X08/clean", plant := "testdata/chain/X08/plant-reroll", target := "clear:I.1", key := "closed_without_change:M1" },
    { check := "finding_dispositions", clean := "testdata/chain/X08/clean", plant := "testdata/chain/X08/plant-words", target := "clear:I.1", key := "fixed_words_present:F1" },
    { check := "findings_dispositions", clean := "testdata/chain/X08/clean", plant := "testdata/chain/X08/plant-swapped-id", target := "findings:I", key := mkKey "unauthorized" [hashAnchor "guard-F", "F-99"] }
  ]
  plants := #[
    plant "finding_closure" "unbound" "clear:I.1" "unbound_settlement:R900",
    plant "finding_closure" "rebind" "clear:I.1" (mkKey "unauthorized_rebind" ["R900", hashAnchor "veto C"]),
    plant "finding_closure" "forbidden" "clear:I.1" (mkKey "forbidden" ["R534", hashAnchor "veto C"]),
    plant "finding_closure" "repeated" "clear:I.1" (mkKey "repeated_settlement" ["R900", hashAnchor "veto C"]),
    plant "finding_closure" "reused" "clear:I.1" (mkKey "settlement_reused" ["R900", hashAnchor "veto C"]),
    plant "finding_closure" "supply-pattern" "clear:I.1" (mkKey "settlement_mismatch" ["R900", hashAnchor "supply"]),
    plant "finding_closure" "forbidden-history" "clear:I.1" (mkKey "forbidden" ["R534", hashAnchor "veto C"]),
    plant "finding_closure" "limited" "clear:I.1" "out_of_scope:R900",
    plant "finding_closure" "unledgered" "clear:I.1" "unledgered:claude:he04a3ac97c39:M1",
    plant "finding_dispositions" "defer" "clear:I.1" "deferred_not_minor:F2",
    plant "finding_dispositions" "raw" "clear:I.1" "raw_missing:claude:F3",
    plant "finding_dispositions" "carbon" "clear:I.1" "carbon_not_fault:CarbonOne",
    plant "finding_dispositions" "carbon-closed" "clear:I.1" "open:CarbonClosed",
    plant "finding_dispositions" "shortcut-closed" "clear:I.1" "shortcut:R534:M1",
    plant "findings_dispositions" "class" "findings:I" (mkKey "class_hidden" [hashAnchor "guard-F", "F-1"]),
    plant "findings_dispositions" "held-fixed" "findings:I" (mkKey "held_as_fixed" [hashAnchor "guard-F", "HeldOne"]),
    plant "findings_dispositions" "reopened" "findings:I" (mkKey "reopened_held" [hashAnchor "guard-F", "ReopenedOne"]),
    plant "findings_dispositions" "retired-roster" "findings:I" "retired_roster:AcceptedRoster",
    plant "finding_closure" "authority-schema" "clear:I.1" "input_malformed:policy/AUTHORITY.toml",
    plant "finding_dispositions" "authority-schema" "clear:I.1" "input_malformed:policy/AUTHORITY.toml",
    plant "findings_dispositions" "authority-schema" "findings:I" "input_malformed:policy/AUTHORITY.toml",
    plant "finding_closure" "no-at" "clear:I.1" "input_missing:--at",
    plant "finding_dispositions" "no-at" "clear:I.1" "input_missing:--at",
    plant "findings_dispositions" "no-at" "findings:I" "input_missing:--at",
    plant "finding_closure" "future" "clear:I.1" (mkKey "unauthorized_rebind" ["R900", hashAnchor "veto C"]),
    plant "finding_dispositions" "future" "clear:I.1" "fixed_unbased:F1",
    plant "findings_dispositions" "future" "findings:I" "unauthorized:AcceptedRoster",
    plant "finding_closure" "fraction" "clear:I.1" (mkKey "unauthorized_rebind" ["R900", hashAnchor "veto C"]),
    plant "finding_dispositions" "fraction" "clear:I.1" "fixed_unbased:F1",
    plant "findings_dispositions" "fraction" "findings:I" "unauthorized:AcceptedRoster",
    plant "finding_closure" "retired" "clear:I.1" (mkKey "unauthorized_rebind" ["R900", hashAnchor "veto C"]),
    plant "finding_dispositions" "retired" "clear:I.1" "fixed_unbased:F1",
    plant "findings_dispositions" "retired" "findings:I" "retired_roster:AcceptedRoster",
    plant "finding_closure" "missing-history" "clear:I.1" "input_missing:evidence/reads/history/claude/I.1",
    plant "finding_closure" "missing-fixed-history" "clear:I.1" s!"input_missing:evidence/reads/history/claude/I.1/{unarchivedSha}.json",
    plant "finding_dispositions" "missing-ledger" "clear:I.1" "input_missing:evidence/reads/FINDINGS.tsv",
    plant "finding_closure" "malformed-readset" "clear:I.1" "input_malformed:evidence/reads/read-sets/I.1.txt",
    plant "findings_dispositions" "empty-register" "findings:I" "input_empty:evidence/findings/register.toml",
    plant "finding_dispositions" "unreadable-ledger" "clear:I.1" "input_unreadable:evidence/reads/FINDINGS.tsv",
    plant "finding_closure" "reordered" "clear:I.1" "closed_without_change:M1",
    plant "findings_dispositions" "decimal" "findings:I" (mkKey "class_hidden" [hashAnchor "external22", "F-1"]),
    -- x08-scope (R474.3, R534.1): an `[[unbound]]` row naming the settlement's own item; `[[forbidden]]`'s `*`
    -- matching a settlement by a finding's id.
    plant "finding_closure" "unbound-items" "clear:I.1" "unbound_settlement:R900",
    plant "finding_closure" "forbidden-every" "clear:I.1" (mkKey "forbidden" ["R534", hashAnchor "S1"])
  ]
  inputs := #["--evidence:reads/", "--evidence:findings/", "--policy:AUTHORITY.toml", "--policy:SETTLEMENT-RULES.toml", "--policy:DISPOSITIONS.toml", "--at", "mishnah/I/NN.md", "book/I/NN.md", "FIXED.file and settlement.bound tree files"]
  causes := #["closed_without_change", "closed_untested", "unledgered", "settlement_reused", "unauthorized_rebind", "repeated_settlement", "unbound_settlement", "forbidden", "out_of_scope", "settlement_mismatch", "raw_missing", "open", "fixed_unbased", "fixed_words_present", "deferred_not_minor", "deferred_unapproved", "deferred_unlisted", "unauthorized", "carbon_not_fault", "shortcut", "roster_missing", "roster_size", "retired_roster", "no_after_tag", "held_as_fixed", "fixed_not_gone", "reopened_held", "class_hidden"]
  cores := #[("finding_closure", .unit closureCore), ("finding_dispositions", .unit dispositionsCore), ("findings_dispositions", .global registerCore)]
}
end V1.Controls.X08

/-! ## Adapter -/
-- File-tier functions are registered from control.cores by All.lean.
