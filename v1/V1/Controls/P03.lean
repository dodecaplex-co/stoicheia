import V1.Controls.P01
namespace V1.Controls.P03
open V1 V1.Chain V1.Controls Process Lean
private def anchor := Process.anchorFor "P03"

abbrev BoardItem := Json
structure BoardEvent where
  raw : Json
  id : String
  state : String
  time : String
  instant : Instant
  detail : Json
  activeProject : Bool := true
  deriving Inhabited, BEq

private def obj (xs : List (String × Json)) : Json := Json.mkObj xs
private def fields (j : Json) : Array (String × Json) :=
  match j with | .obj o => o.toArray | _ => #[]

private partial def jsonEq (a b : Json) : Bool :=
  match a, b with
  | .num x, .num y => !JsonNumber.lt x y && !JsonNumber.lt y x
  | .arr x, .arr y => x.size == y.size && (x.zip y).all (fun (a,b) => jsonEq a b)
  | .obj x, .obj y => x.toArray.size == y.toArray.size && x.toArray.all (fun (k,v) => (y.get? k).any (jsonEq v))
  | _, _ => a == b

def fullItem (node : Json) (before : Json := .null) : Except String Json := do
  let content := jv node "content"
  let mut fs := obj [("Card", .str ""), ("Card state", .str "")]
  for v in ja (jv node "fieldValues") "nodes" do
    if (v.getObjVal? "field").isOk then
      let name := js (jv v "field") "name"
      if name.isEmpty then throw "field name absent"
      let value := (v.getObjVal? "text").toOption <|> (v.getObjVal? "name").toOption <|>
        (v.getObjVal? "date").toOption <|> (v.getObjVal? "number").toOption
      fs := fs.setObjVal! name (value.getD .null)
  let title := (fs.getObjVal? "Title").toOption.getD (jv content "title")
  if title != jv content "title" then throw "full read: Title and content title disagree"
  fs := obj ((fields fs).toList.filter (·.1 != "Title"))
  return obj [("id", jv node "id"), ("title", jv content "title"), ("archived", jv node "isArchived"),
    ("type", jv node "type"), ("draft", jv before "draft"),
    ("number", (content.getObjVal? "number").toOption.getD (toJson (0 : Nat))),
    ("issue_state", (content.getObjVal? "state").toOption.getD (.str "")), ("fields", fs)]

def snapshotItem (r : Json) : Json := obj [
  ("id", jv r "id"), ("title", if jv r "draft" == .null || jv r "draft" == .str "" then .null else jv r "title"),
  ("archived", jv r "arch"), ("type", .str (if jv r "number" == toJson (0 : Nat) then "DRAFT_ISSUE" else "ISSUE")),
  ("draft", jv r "draft"), ("number", jv r "number"), ("issue_state", jv r "istate"),
  ("fields", obj [("Card", jv r "card"), ("Card state", jv r "state"), ("Release state", .null)])]

-- This is the vendored append-order fold, including conflicting identities and old-value checks.
def replayChecked (events : Array BoardEvent) (atTime? : Option Instant := none) : Except String (Std.HashMap String BoardItem) := do
  let mut items : Std.HashMap String BoardItem := {}
  let mut seen : Std.HashMap String Json := {}
  let mut baseline := false
  for e in events do
    if !e.activeProject then continue
    if atTime?.any (!e.instant.le ·) then continue
    if let some old := seen[e.id]? then
      if !jsonEq old e.raw then throw s!"conflicting board event: {e.id}"
      continue
    seen := seen.insert e.id e.raw
    let d := e.detail
    if !(#["baseline", "applied"].contains e.state) || jb d "covered_by_baseline" then continue
    let op := js d "op"
    let full := js d "field" == "all-fields"
    if op == "baseline" then
      if baseline && !full then throw "second board baseline"
      baseline := true
    else if !baseline then throw "board mutation before its baseline"
    let iid := js d "item_id"
    let item := items[iid]?.getD .null
    if op != "baseline" && jb d "old_known" then
      let old := if op == "add_draft" || op == "add_issue" then item
        else if js d "field" == "archived" then jv item "archived" else jv (jv item "fields") (js d "field")
      if !jsonEq old (jv d "old") then throw s!"old value disagrees at {e.id}"
    if op == "baseline" then
      let rs := ja d "new"
      if !full && !items.isEmpty then throw "a baseline must precede mutations"
      let ids := rs.map (js · "id")
      for r in rs do
        let id := js r "id"
        let normalized ← if full then fullItem r (items[id]?.getD .null) else pure (snapshotItem r)
        items := items.insert id normalized
      if full then
        for (id, item) in items.toArray do
          if !ids.contains id && jv item "archived" == .bool false then items := items.insert id (item.setObjVal! "archived" .null)
    else if op == "add_draft" || op == "add_issue" then
      items := items.insert iid (if item != .null then item.setObjVal! "archived" (.bool false) else jv d "new")
    else
      let item := if item == .null then obj [("id", .str iid), ("title", .null), ("archived", .null), ("type", .null), ("draft", .null), ("number", .null), ("issue_state", .null), ("fields", obj [])] else item
      if op == "set_field" then items := items.insert iid (item.setObjVal! "fields" ((jv item "fields").setObjVal! (js d "field") (jv d "new")))
      else if op == "archive" || op == "unarchive" then items := items.insert iid (item.setObjVal! "archived" (jv d "new"))
      else throw s!"unsupported board operation: {op}"
  if !baseline then throw "no board baseline is available at the requested time"
  return items

-- Public pure replay keeps errors explicit; the verdict never substitutes an empty board for a bad replay.
def replay (events : Array BoardEvent) (at? : Option String := none) : Except String (Std.HashMap String BoardItem) :=
  replayChecked events (at?.bind parseRfc3339)

structure State where
  events : Array BoardEvent
  unlanded : Array BoardEvent
  capture : Array Json
  full : Bool
  now : Instant
  limit : Nat
  defaultStatus : String
  legacy : Array String
  deriving Inhabited

private def validateFull (a : String) (r : Json) : CheckM Unit := do
  let _ ← nonempty a r "id"
  let _ ← nonempty a r "type"
  -- S5 wave 2, P03 hole 5: a full read observes each card's content and its title; a node without them is malformed,
  -- never a card whose title silently compares as null.
  match jv r "content" with | .obj _ => pure () | _ => throw (malformed a "content object required")
  let _ ← nonempty a (jv r "content") "title"
  let _ ← liftE ((r.getObjValAs? Bool "isArchived").mapError (fun _ => malformed a "isArchived boolean required"))
  let values ← liftE (((jv r "fieldValues").getObjValAs? (Array Json) "nodes").mapError (fun _ => malformed a "fieldValues.nodes array required"))
  for value in values do
    match value with | .obj _ => pure () | _ => throw (malformed a "field node object required")
    if (value.getObjVal? "field").isOk then
      let _ ← nonempty a (jv value "field") "name"
  let _ ← liftE ((fullItem r).mapError (malformed a))

private def validateNarrow (a : String) (r : Json) : CheckM Unit := do
  let _ ← nonempty a r "id"
  for k in #["title", "draft", "arch", "number", "istate", "card", "state"] do
    require ((r.getObjVal? k).isOk) a s!"narrow snapshot omits {k}"
  require ((r.getObjValAs? Bool "arch").isOk && (jv r "number").getNum?.isOk) a "invalid narrow snapshot type"

def parseEvents (a : String) (rs : Array Json) (project : String) (outbox : Bool) : CheckM (Array BoardEvent) := do
  let mut out := #[]
  for r in rs do
    let kind ← nonempty a r "kind"
    if outbox then require (kind == "board") a "non-board event in outbox"
    if kind != "board" then continue
    let d := jv r "detail"
    let id ← nonempty a d "id"
    let projectId ← nonempty a d "project_id"
    let state ← nonempty a r "state"
    -- S5 wave 2, P03 hole 6: the states the replay and the deadline read; any other state is malformed, never an
    -- event silently dropped from both.
    require (#["baseline", "applied", "planned", "failed"].contains state) a s!"unknown event state {state}"
    let time ← nonempty a r "t"
    let some instant := parseRfc3339 time | throw (malformed a "event time needs timezone")
    let op ← nonempty a d "op"
    require ((state == "baseline") == (op == "baseline")) a "baseline state and op must match"
    if op == "baseline" then
      let nodes ← liftE ((d.getObjValAs? (Array Json) "new").mapError (fun _ => malformed a "baseline new must be array"))
      let mut ids := #[]
      for node in nodes do
        if js d "field" == "all-fields" then validateFull a node else validateNarrow a node
        let id := js node "id"
        require (!ids.contains id) a "duplicate baseline item"
        ids := ids.push id
    else
      require (#["add_draft", "add_issue", "set_field", "archive", "unarchive"].contains op) a s!"unsupported board operation {op}"
      let _ ← nonempty a d "item_id"
      require ((d.getObjVal? "new").isOk && (d.getObjValAs? Bool "old_known").isOk) a "new and boolean old_known required"
      if jb d "old_known" then require ((d.getObjVal? "old").isOk) a "old value required"
      let _ ← nonempty a d "field"
    out := out.push ⟨r, id, state, time, instant, d, projectId == project⟩
  return out

def load (inp : CoreIn) : CheckM State := do
  let cap ← capture inp "p03" #["capture.json", "capture-observation.json", "main-events.jsonl", "main.sha"]
  let now ← evaluation inp "p03" cap
  let pol ← policy inp "p03" #["board_limit_min", "project_id", "default_status"]
  let some project := valFieldStr? pol "project_id" | throw (malformed "policy/PROCESS.toml" "project_id required")
  let some defaultStatus := valFieldStr? pol "default_status" | throw (malformed "policy/PROCESS.toml" "default_status required")
  let events ← parseEvents "evidence/process/p03/main-events.jsonl" (← rows inp "p03" "main-events.jsonl") project false
  require (hex (trim (← packet inp "p03" "main.sha")) 40) "evidence/process/p03/main.sha" "expected 40 hex"
  let some ev := inp.evidence? | throw (inputMissing "--evidence" "missing --evidence")
  let dir := ev / "process/p03/outbox"
  -- Git keeps no empty folder, so an outbox with no change file is absent in a checkout: absent reads as empty, as
  -- the vendored script's glob does. A symlink or other non-folder outbox is unreadable. The read is guarded with
  -- `tryCatchThe IO.Error`: a plain `try ... catch` in `CheckM` catches a `Finding`, never the IO error.
  let entries ← tryCatchThe IO.Error
    (do
      if (← dir.symlinkMetadata).type != .dir then
        throw (inputUnreadable "evidence/process/p03/outbox" "outbox is a symlink or not a directory")
      dir.readDir)
    (fun e => match e with
      | .noFileOrDirectory .. => pure #[]
      | _ => throw (inputUnreadable "evidence/process/p03/outbox" "unreadable outbox directory"))
  let mut merged := events
  let mut unlanded := #[]
  for entry in entries.qsort (fun a b => a.fileName < b.fileName) do
    require (entry.fileName.endsWith ".jsonl") "evidence/process/p03/outbox" "unexpected outbox file"
    let rs ← rows inp "p03" s!"outbox/{entry.fileName}"
    let es ← parseEvents s!"evidence/process/p03/outbox/{entry.fileName}" rs project true
    for e in es do
      match merged.find? (·.id == e.id) with
      | some old => require (jsonEq old.raw e.raw) "evidence/process/p03/outbox" s!"conflicting board event {e.id}"
      | none =>
        merged := merged.push e
        if e.activeProject then unlanded := unlanded.push e
  let raw ← packet inp "p03" "capture.json"
  let full := (trim raw).startsWith "["
  let captured ← if full then
      liftE (((Json.parse raw).bind (·.getArr?)).mapError (fun _ => malformed "evidence/process/p03/capture.json" "invalid full capture"))
    else jsonRows "evidence/process/p03/capture.json" raw
  let observed ← observation inp "p03" "capture-observation.json"
  require (observed.status == 200 && jsonEq observed.body (.arr captured)) "evidence/process/p03/capture-observation.json" "observation does not bind the successful captured board read"
  require (((parseRfc3339 observed.observed_at).getD now).le cap) "evidence/process/p03/capture-observation.json" "observation is after capture"
  if captured.isEmpty then throw (inputEmpty "evidence/process/p03/capture.json" "no captured cards")
  let mut ids := #[]
  for r in captured do
    if full then validateFull "evidence/process/p03/capture.json" r else validateNarrow "evidence/process/p03/capture.json" r
    let id := js r "id"
    require (!ids.contains id) "evidence/process/p03/capture.json" "duplicate captured card"
    ids := ids.push id
  let mut legacy := #[]
  -- Present means any entry there, a dangling symlink included (which `packet` then refuses), never only a readable file.
  let deltaPresent ← tryCatchThe IO.Error
    (do let _ ← (ev / "process/p03/DELTA-added.tsv").symlinkMetadata; pure true) (fun _ => pure false)
  if deltaPresent then
    legacy := ((← packet inp "p03" "DELTA-added.tsv").splitOn "\n").filter (!·.isEmpty) |>.toArray
    -- S5 wave 2, P03 hole 3: a present legacy log of blank lines is empty, never a vacuous pass.
    if legacy.isEmpty then throw (inputEmpty "evidence/process/p03/DELTA-added.tsv" "legacy log holds no rows")
  return { events := merged, unlanded, capture := captured, full, now, limit := ← policyNat pol "board_limit_min", defaultStatus, legacy }

def pending (s : State) : Array (String × String) := Id.run do
  -- S5 wave 2, P03 hole 2: only the active project's failures cancel its requests, as the replay reads only it.
  let failed := s.events.filter (fun e => e.activeProject && e.state == "failed") |>.map (fun e => js e.detail "request_id")
  let mut changes : Array (String × String) := #[]
  for e in s.unlanded do
    if !(#["applied", "planned"].contains e.state) || js e.detail "op" == "baseline" then continue
    let req := js e.detail "request_id"
    if !req.isEmpty && failed.contains req then continue
    let key := if req.isEmpty then e.id else req
    match changes.findIdx? (·.1 == key) with
    | none => changes := changes.push (key, e.time)
    | some i =>
      let cur := (parseRfc3339 changes[i]!.2).getD e.instant
      if e.instant.le cur && (!cur.le e.instant || e.time < changes[i]!.2) then
        changes := changes.set! i (key, e.time)
  return changes

-- Dated legacy rows are authoritative. Clock-only rows use the recorded full read's day and midnight rollover.
def legacyChanges (s : State) : Except String (Array (String × String)) := do
  if s.legacy.isEmpty then return #[]
  -- S5 wave 2, P03 hole 2: the active project's reads and applications only, and a latest read time that does not
  -- parse is malformed, never replaced by the event's own time.
  let reads := s.events.filter (fun e => e.activeProject && e.state == "baseline" && !(js (jv e.detail "source") "read_at").isEmpty)
  if reads.isEmpty then throw "cannot date legacy added.tsv without its recorded full read"
  let full := reads.filter (fun e => js e.detail "field" == "all-fields")
  let rs := if full.isEmpty then reads else full
  let start := js (jv rs[0]!.detail "source") "read_at"
  let some latest := parseRfc3339 (js (jv rs.back!.detail "source") "read_at") | throw "invalid full read timestamp"
  let some read := parseRfc3339 start | throw "invalid full read timestamp"
  let mut dayOffset : Int := 0
  let mut dayBase := takeStr start 10
  let mut previous := ""
  let mut last : Std.HashMap String Instant := {}
  let mut known := (← replayChecked s.events).toArray.map (·.1)
  let mut changes := #[]
  for row in s.legacy do
    let cells := row.splitOn "\t" |>.toArray
    if cells.size != 4 then throw "legacy row needs clock, card, state, item"
    let clock := cells[0]!
    let iid := cells[3]!
    let stamp ← if clock.contains 'T' then do
      dayBase := takeStr clock 10
      dayOffset := 0
      previous := String.ofList (clock.toList.drop 11 |>.take 8)
      pure clock
    else do
      let hh := clock.splitOn ":"
      if hh.length != 3 then throw "invalid legacy clock"
      if !previous.isEmpty && clock < previous then dayOffset := dayOffset + 86400
      previous := clock
      pure (dayBase ++ "T" ++ clock ++ (if start.endsWith "Z" then "Z" else String.ofList (start.toList.drop (start.length-6))))
    let some parsed := parseRfc3339 stamp | throw "invalid legacy timestamp"
    let whenTime := if clock.contains 'T' then parsed else { parsed with secs := parsed.secs + dayOffset }
    let lower := last[iid]?.getD read
    last := last.insert iid whenTime
    if whenTime.le latest then continue
    let canonicalStamp := utcMillis whenTime
    if !known.contains iid then changes := changes.push (iid, canonicalStamp); known := known.push iid
    for (field, value) in #[("Card", cells[1]!), ("Card state", cells[2]!)] do
      let applied := s.events.any (fun e => e.activeProject && e.state == "applied" && js e.detail "item_id" == iid && js e.detail "op" == "set_field" && js e.detail "field" == field && jv e.detail "new" == .str value && !e.instant.le lower && e.instant.le whenTime)
      let items ← replayChecked s.events (some whenTime)
      let holds := (items[iid]?).any (fun item => jv (jv item "fields") field == .str value)
      if !applied && !holds then changes := changes.push (iid ++ ":" ++ field, canonicalStamp)
  return changes

structure Report where
  findings : Array Finding
  differences : Nat
  changes : Array (String × String)
  oldest : String
  ageTenths : Nat
  deriving Inhabited

def judge (s : State) : Except Finding Report := do
  let a := "evidence/process/p03/main-events.jsonl"
  let items ← (replayChecked s.events).mapError (malformed a)
  let mut expected : Std.HashMap String Json := {}
  for node in s.capture do
    let r ← if s.full then (fullItem node).mapError (malformed "evidence/process/p03/capture.json") else pure (snapshotItem node)
    if jv r "archived" == .bool false then expected := expected.insert (js r "id") r
  let actual := items.filter (fun _ r => jv r "archived" == .bool false)
  let ids := (expected.toArray.map (·.1) ++ actual.toArray.map (·.1)).toList.eraseDups.toArray.qsort (· < ·)
  let mut fs : Array Finding := #[]
  let mut differing := #[]
  -- Add-draft Status exemption tracks the last observation/mutation origin exactly.
  let mut created : Std.HashMap String Bool := {}
  let mut originSeen := #[]
  for e in s.events do
    if !e.activeProject || originSeen.contains e.id then continue
    originSeen := originSeen.push e.id
    if !(#["baseline", "applied"].contains e.state) || jb e.detail "covered_by_baseline" then continue
    if js e.detail "op" == "baseline" then
      for r in ja e.detail "new" do created := created.insert (js r "id") false
    else
      let iid := js e.detail "item_id"
      if js e.detail "op" == "add_draft" && !created.contains iid then created := created.insert iid true
      else if !created.contains iid || js e.detail "field" == "Status" then created := created.insert iid false
  for id in ids do
    match expected[id]?, actual[id]? with
    | some want, some got =>
      let wantFs := jv want "fields"
      let gotFs := jv got "fields"
      -- S5 wave 2, P03 hole 1: card keys and custom fields are compared separately, each against its own side; a
      -- custom field named like a card key (`type`, `draft`, `title`) is a custom field, never skipped or crossed.
      for (field, value) in (fields want).filter (fun p => p.1 != "fields") do
        -- Full captures do not observe a draft content id.
        if s.full && field == "draft" then continue
        if jsonEq (jv got field) value then continue
        fs := fs.push ⟨mkKey "card_differs" [anchor id, anchor field], ""⟩
        differing := differing.push id
      for (field, value) in fields wantFs do
        let gotValue := jv gotFs field
        if jsonEq gotValue value then continue
        if s.full && #["Card", "Card state"].contains field && gotValue == .null && value == .str "" then continue
        if s.full && field == "Status" && gotValue == .null && value == .str s.defaultStatus && created[id]?.getD false then continue
        fs := fs.push ⟨mkKey "card_differs" [anchor id, anchor field], ""⟩
        differing := differing.push id
      if s.full then
        for (field, value) in fields gotFs do
          if !(wantFs.getObjVal? field).isOk && value != .null && value != .str "" then
            fs := fs.push ⟨mkKey "card_differs" [anchor id, anchor field], ""⟩
            differing := differing.push id
    | _, _ =>
      fs := fs.push ⟨mkKey "card_differs" [anchor id, "presence"], ""⟩
      differing := differing.push id
  let changes := pending s ++ (← (legacyChanges s).mapError (malformed "evidence/process/p03/DELTA-added.tsv"))
  -- S5 wave 2, P03 hole 4: a strict order with a tie-break on (identity, time), so tied changes do not move the key.
  let sorted := changes.qsort (fun a b =>
    let ta := (parseRfc3339 a.2).getD s.now
    let tb := (parseRfc3339 b.2).getD s.now
    if !(ta.le tb && tb.le ta) then ta.le tb
    else if a.1 != b.1 then a.1 < b.1
    else a.2 < b.2)
  let oldest := sorted[0]?.map (·.2) |>.getD "none"
  let old := (parseRfc3339 oldest).getD s.now
  if !sorted.isEmpty && late s.now old s.limit then
    fs := fs.push ⟨mkKey "change_late" [hashAnchor (sorted[0]!.1 ++ "|" ++ oldest)], ""⟩
  let ageTenths := ((s.now.secs - old.secs).toNat + 3) / 6
  let differences := differing.toList.eraseDups.length
  let summary := s!"board-lag: {if fs.isEmpty then "OK" else "FAIL"} {differences} cards differing; {changes.size} changes not yet events; oldest unlanded change {oldest} ({ageTenths/10}.{ageTenths%10} min)"
  return { findings := fs.map (fun f => { f with msg := summary }), differences, changes, oldest, ageTenths }

def getReport (inp : CoreIn) : CheckM Report := do liftE (judge (← load inp))
def core (inp : CoreIn) : IO CoreOut := outcome do return (← getReport inp).findings

def legacySummary (inp : CoreIn) (_out : CoreOut) : IO String := do
  match ← (getReport inp).run with
  | .error _ => return "board-lag: FAIL unknown cards differing; unknown changes not yet events; oldest unlanded change unknown (unknown min)"
  | .ok r => return s!"board-lag: {if r.findings.isEmpty then "OK" else "FAIL"} {r.differences} cards differing; {r.changes.size} changes not yet events; oldest unlanded change {r.oldest} ({r.ageTenths/10}.{r.ageTenths%10} min)"
def legacyLines (inp : CoreIn) (out : CoreOut) : IO (Array String) := do return #[← legacySummary inp out]

/-! ## Adapter -/
def control : Control := {
  id := "P03", family := "process", scope := "global", control := "Board equals replay and outstanding changes meet the ruled deadline"
  redWhen := "card difference or late change", upstream := "-", release := "all"
  edges := #[{ id := "board_lag", fromPats := #["process", "policy", "evaluation"], toPat := "process-ok", check := "board_lag", status := .built, order := 1420 }]
  routes := #[{ check := "board_lag", clean := "testdata/chain/P03/clean", plant := "testdata/chain/P03/plant-card_differs", target := "process-ok", key := "card_differs:CardB:Status" }]
  plants := #[
    { check := "board_lag", fixture := "testdata/chain/P03/plant-change_late-reordered", target := "process-ok", key := "change_late:h932ef338493d" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-at_missing", target := "process-ok", key := "input_missing:--at" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-capture_time_mismatch", target := "process-ok", key := "capture_time_mismatch:evidence/process/p03/CAPTURE.toml" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-change_late", target := "process-ok", key := "change_late:h932ef338493d" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-event_timezone", target := "process-ok", key := "input_malformed:evidence/process/p03/main-events.jsonl" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-evidence_absent", target := "process-ok", key := "input_missing:--evidence" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-input_empty", target := "process-ok", key := "input_empty:evidence/process/p03/main-events.jsonl" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-input_malformed", target := "process-ok", key := "input_malformed:evidence/process/p03/main-events.jsonl" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-input_missing", target := "process-ok", key := "input_missing:evidence/process/p03/main-events.jsonl" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-input_unreadable", target := "process-ok", key := "input_unreadable:evidence/process/p03/main-events.jsonl" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-policy_missing", target := "process-ok", key := "input_missing:policy/PROCESS.toml" },
    { check := "board_lag", fixture := "testdata/chain/P03/plant-reordered", target := "process-ok", key := "card_differs:CardB:Status" }
  ]
  inputs := #["--evidence:process/p03", "--policy:PROCESS.toml", "--at"]
  causes := #["card_differs", "change_late", "capture_time_mismatch"]
  cores := #[("board_lag", .global core)]
  folds := #["C-25"]
  legacySummary? := some legacySummary }
end V1.Controls.P03
