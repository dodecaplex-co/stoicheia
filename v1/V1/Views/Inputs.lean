import V1.Views.Helpers
import V1.Chain.CitationGrammar
namespace V1.Views
open Lean

def requireObject (j : Json) (p : String) : M Unit := do
 if !(j.getObj?).isOk then badAt p "invalid" "expected object"
def requireArray (j : Json) (p : String) : M Unit := do
 if !(j.getArr?).isOk then badAt p "invalid" "expected array"
def requireString (j : Json) (p : String) : M Unit := do
 if !(j.getStr?).isOk || (trim (js j)).isEmpty then badAt p "invalid" "expected nonempty string"
def required (j : Json) (k p : String) : M Json := do
 if !has j k then badAt (p ++ "." ++ k) "missing" "missing field"
 return jf j k
def stringList (j : Json) (p : String) : M Unit := do
 requireArray j p
 for x in ja j do requireString x p

def validateUnits : M Unit := do
 let j ← loadJson "units/units.json"
 requireObject j "units/units.json"
 let schema ← required j "schema" "units/units.json"
 if js schema != "stoicheia.unit-graph/3" then badAt "units/units.json.schema" "invalid" "unsupported schema"
 let rows ← required j "units" "units/units.json"
 requireArray rows "units/units.json.units"
 let mut seen := #[]
 for row in ja rows do
  requireObject row "units/units.json.units"
  let k ← required row "kind" "units/units.json.units"
  requireString k "units.kind"
  if js k == "proposition" then
   let s ← required row "short" "units/units.json.units"
   requireString s "units.short"
   if (js s).startsWith "I." then seen := seen.push (js s)
 if sorted seen != sorted ((Array.range 48).map fun n => s!"I.{n+1}") then
  badAt "units/units.json.units" "invalid" "expected exactly I.1 through I.48, once each"

def validateSite (s : Json) (p : String) : M Unit := do
 requireObject s p
 for k in #["file", "name"] do requireString (← required s k p) (p ++ "." ++ k)
 let n ← required s "line" p
 if n.getNat?.toOption.getD 0 == 0 then badAt (p ++ ".line") "invalid" "expected positive integer"

/-- R597 reads every entry's caller sites before projecting the edition. All
    faults in a site retain the entry's shared_steps identity. -/
def validateSharedSites (entry : Json) : M Unit := do
 let path := "facts.json." ++ str entry "ref"
 let anchor := path ++ ".shared_steps"
 try
  let sites ← required entry "shared_steps" path
  requireArray sites anchor
  for site in ja sites do
   validateSite site anchor
   stringList (← required site "brings_in" anchor) (anchor ++ ".brings_in")
 catch es => throw (es.map fun e => {e with anchor, message := e.anchor ++ ": " ++ e.message})

/-- Before a release projection, every entry must be assignable to a supported
    book. Only the body of a canonical unpublished entry may be ignored. -/
def validateFactRefs (entries : Json) : M Unit := do
 let mut seen := #[]
 for e in ja entries do
  requireObject e "facts.json.propositions"
  let ref ← required e "ref" "facts.json.propositions"
  requireString ref "facts.json.ref"
  let ref := js ref
  let r := parseRef ref
  if r.n == 0 || r.label != ref || !books.any (fun (book,count) => r.book == book && r.n <= count) then
   badAt ("facts.json." ++ ref) "invalid" "invalid canonical reference in supported books"
  if seen.contains ref then badAt ("facts.json." ++ ref) "duplicate" "duplicate reference"
  seen := seen.push ref

def validateFacts (j : Json) (requiredBooks : Array String := #["I"]) (allowExternal : Bool := false) : M Unit := do
 requireObject j "facts.json"
 let es ← required j "propositions" "facts.json"
 requireArray es "facts.json.propositions"
 if (ja es).isEmpty then badAt "facts.json.propositions" "empty" "no entries"
 validateFactRefs es
 for k in #["vocabulary", "shared_step_axioms", "shared_steps_through", "step_calls"] do requireObject (← required j k "facts.json") ("facts.json." ++ k)
 for (k, v) in jp (jf j "vocabulary") do requireString v ("facts.json.vocabulary." ++ k)
 for field in #["shared_step_axioms", "step_calls"] do
  for (k, v) in jp (jf j field) do stringList v ("facts.json." ++ field ++ "." ++ k)
 let mut seen := #[]
 for e in ja es do
  requireObject e "facts.json.propositions"
  let ref ← required e "ref" "facts.json.propositions"
  requireString ref "facts.json.ref"
  let ref := js ref
  let path := "facts.json." ++ ref
  if seen.contains ref then badAt path "duplicate" "duplicate reference"
  seen := seen.push ref
  let r := parseRef ref
  if r.n == 0 || r.label != ref then badAt path "invalid" "invalid canonical reference"
  for k in #["kind", "status", "name", "statement", "enunciation"] do requireString (← required e k path) (path ++ "." ++ k)
  if str e "kind" != r.kind then badAt (path ++ ".kind") "invalid" "kind disagrees with reference"
  if !(#["proved", "proved-pending", "sketched"].contains (str e "status")) then badAt (path ++ ".status") "invalid" "unknown status"
  for k in #["axioms", "direct_axioms", "own_axioms", "common_notions", "cites"] do stringList (← required e k path) (path ++ "." ++ k)
  if r.kind == "proposition" then stringList (← required e "attached" path) (path ++ ".attached")
  requireObject (← required e "inherited" path) (path ++ ".inherited")
  for (k, v) in jp (jf e "inherited") do
   requireArray v (path ++ ".inherited." ++ k)
   for site in ja v do validateSite site (path ++ ".inherited." ++ k)
  requireArray (← required e "shared_steps" path) (path ++ ".shared_steps")
  for s in arr e "shared_steps" do
   validateSite s (path ++ ".shared_steps")
   stringList (← required s "brings_in" path) (path ++ ".shared_steps.brings_in")
   if !has (jf j "shared_step_axioms") (str s "name") then badAt ("facts.json.shared_step_axioms." ++ str s "name") "missing" "missing step axioms"
 for (book,count) in books do
  if !requiredBooks.contains book then continue
  for ref in (Array.range count).map (fun n => s!"{book}.{n+1}") do
   if !seen.contains ref then badAt ("facts.json." ++ ref) "missing" "missing proposition"
 for e in ja es do
  for k in #["cites", "attached"] do
   for r in strs e k do
    let ref := parseRef r
    if ref.n == 0 || ref.label != r then
     badAt ("facts.json." ++ str e "ref" ++ "." ++ k) "invalid-reference" r
    if k == "cites" && allowExternal && !requiredBooks.contains ref.book then continue
    if !seen.contains r then badAt ("facts.json." ++ str e "ref" ++ "." ++ k) "unknown-reference" r
 for (name, s) in jp (jf j "shared_steps_through") do
  validateSite (put s "name" (.str name)) ("facts.json.shared_steps_through." ++ name)
  for k in #["brings_in", "axioms"] do stringList (← required s k ("facts.json.shared_steps_through." ++ name)) ("facts.json.shared_steps_through." ++ name ++ "." ++ k)

-- Review H1: `[review].author` (the cut's review/SCHEMA.md) and `[review].restamp` (B-25's pin sign-off) are
-- accepted as non-empty strings and render no byte.
/-- Record schema is data about input fields,  never executable Python. -/
def schema : Array (String × Array (String × String)) := #[
 ("statement", #[("scope", "s!"), ("hypotheses", "a"), ("omitted", "a"), ("note", "s"), ("short", "s"), ("fingerprint", "s"), ("companions", "a"), ("by_companion", "a"), ("reading", "s")]), ("route", #[("kind", "s!"), ("note", "s")]), ("representation", #[("tags", "a!"), ("note", "s")]), ("overlap", #[("rule", "s!"), ("also", "a"), ("kind", "s!"), ("note", "s")]), ("coverage", #[("checked", "a"), ("explains", "a"), ("text_only", "a")]), ("passage", #[("at", "s!"), ("kind", "s!"), ("helper", "s"), ("note", "s"), ("unused", "names")]), ("idle", #[("at", "s!"), ("calls", "a!"), ("uncarried", "b")]), ("figure", #[("case", "s"), ("every_case", "b"), ("some_cases", "b"), ("note", "s")]), ("review", #[("stage", "s!"), ("author", "s"), ("commit", "s"), ("lean", "s"), ("text", "s"), ("page", "s"), ("lemmas", "s"), ("verdict", "s"), ("restamp", "s"), ("unread", "a"), ("read", "s"), ("read_lean", "s"), ("gate", "s"), ("settled", "s"), ("reviewer", "s!"), ("run", "s"), ("items", "o")])]

def validateTerms (j : Json) : M Json := do
 let p := "review/terms.toml"
 requireObject j p
 if (jp j).map (·.1) != #["tag"] || (jp (jf j "tag")).isEmpty then badAt p "invalid" "expected nonempty tag tables only"
 let mut errors := #[]
 for (name, t) in jp (jf j "tag") do
  let anchor := p ++ ".tag." ++ name
  if !fullmatch "[a-z][a-z0-9]*(?:-[a-z0-9]+)*" name then errors := errors.push {anchor, condition := "invalid-name", message := "tag name"}
  if !(has t "kind" && has t "meaning") || (jp t).any (fun (k, _) => !(#["kind", "meaning", "badge"].contains k)) then
   errors := errors.push {anchor, condition := "invalid-fields", message := "tag fields"}
  if !(#["scope", "representation"].contains (str t "kind")) then errors := errors.push {anchor := anchor ++ ".kind", condition := "invalid", message := "unknown tag kind"}
  for k in #["meaning", "badge"] do
   if k == "meaning" || has t k then
    if !(jf t k).getStr?.isOk || (trim (str t k)).isEmpty || contains (str t k) "\n" || (k == "badge" && (str t k).length > 70) then
     errors := errors.push {anchor := anchor ++ "." ++ k, condition := "invalid", message := "one line of words required"}
 if !errors.isEmpty then throw errors
 return jf j "tag"

/-- All schema faults have field anchors; no key is parsed from prose errors. -/
def validateRecord (input : Json) (book : String) (n : Nat) (h : Heath) (terms : Json) : M Json := do
 let path := s!"review/{book}/{pad n}.toml"
 let mut errors : Array Cause := #[]
 for s in #["statement", "route", "review"] do
  if !has input s then errors := errors.push {anchor := path ++ "." ++ s, condition := "missing", message := "required section"}
 for (sec, v) in jp input do
  if sec == "eye" then
   if !(v.getArr?.isOk) || (ja v).isEmpty || (ja v).any (fun x => !x.getStr?.isOk || (trim (js x)).isEmpty) then
    errors := errors.push {anchor := path ++ ".eye", condition := "invalid", message := "nonempty list of strings"}
   continue
  let some (_, fields) := schema.find? (·.1 == sec) | errors := errors.push {anchor := path ++ "." ++ sec, condition := "unknown-section", message := "unknown section"}; continue
  let overlapArray := sec == "overlap" && v.getArr?.isOk
  let fields := if sec == "route" then fields ++ #[("length_reason", "s"), ("citation_departures", "departures")]
    else if sec == "overlap" then fields.push ("row_digest", if overlapArray then "s!" else "s") else fields
  let tables := if sec == "passage" || sec == "idle" || overlapArray then ja v else #[v]
  if overlapArray && tables.isEmpty then errors := errors.push {anchor := path ++ ".overlap", condition := "empty", message := "expected at least one overlap"}
  if (sec == "passage" || sec == "idle") && !v.getArr?.isOk then errors := errors.push {anchor := path ++ "." ++ sec, condition := "invalid", message := "expected array of tables"}
  for i in [:tables.size] do
   let t := tables[i]!
   let anchor := path ++ "." ++ sec ++ (if sec == "passage" || sec == "idle" then "." ++ digest12 (plain (str t "at")) else if overlapArray then "." ++ digest12 (str t "rule" ++ ":" ++ str t "kind") else "")
   if !t.getObj?.isOk then errors := errors.push {anchor, condition := "invalid", message := "expected table"}
   for (k, _) in jp t do
    if !fields.any (·.1 == k) then errors := errors.push {anchor := anchor ++ "." ++ k, condition := "unknown-field", message := "unknown field"}
   for (k, kind) in fields do
    let anchor := anchor ++ "." ++ k
    if !has t k then
     if kind.endsWith "!" then errors := errors.push {anchor, condition := "missing", message := "required field"}
     continue
    let x := jf t k
    let valid := if kind.startsWith "s" then x.getStr?.isOk && !(trim (js x)).isEmpty
     else if kind.startsWith "a" || kind == "names" then x.getArr?.isOk && (ja x).all (fun v => v.getStr?.isOk && !(trim (js v)).isEmpty)
     else if kind == "departures" then x.getArr?.isOk
     else if kind == "b" then x.getBool?.isOk else x.getObj?.isOk
    if !valid then errors := errors.push {anchor, condition := "invalid-type", message := "invalid field type"}
    if kind == "names" && ((jss x).isEmpty || unique (jss x) != jss x || (jss x).any (fun x => x == "_" || !fullmatch "[^\\W\\d][\\w'!?₀-₉]*" x)) then
     errors := errors.push {anchor, condition := "invalid-names", message := "expected distinct bound identifiers"}
 -- New schema fields are validated in full, then projected onto the old view
 -- schema. Their declarations never add prose to the generated views.
 let addNew := fun (es : Array Cause) (field condition message : String) => es.push {anchor := path ++ "." ++ field, condition, message}
 let routeInput := jf input "route"
 if has routeInput "length_reason" && str routeInput "kind" == "euclid" then
  errors := addNew errors "route.length_reason" "route-conflict" "a length reason names a departure"
 let mut citationKeys : Array String := #[]
 for d in arr routeInput "citation_departures" do
  let field := "route.citation_departures"
  if !d.getObj?.isOk then errors := addNew errors field "invalid" "expected departure table"
  for (k,_) in jp d do
   if !#["keys", "reason", "passage"].contains k then errors := addNew errors (field ++ "." ++ k) "unknown-field" "unknown departure field"
  let keys := jf d "keys"
  -- renderfix (26 Nov 2026): a key is E05's own, by E05's grammar (`V1.Chain.validCitationKey`:
  -- `extra|missing:<12-hex sentence anchor>:<Name>`), not render.py's `s<N>` form, which E05 refuses
  if !has d "keys" then errors := addNew errors (field ++ ".keys") "missing" "required keys"
  else if !keys.getArr?.isOk || (ja keys).isEmpty || (ja keys).any (fun k => !k.getStr?.isOk || !V1.Chain.validCitationKey (js k)) then
   errors := addNew errors (field ++ ".keys") "invalid" "nonempty list of citation keys required"
  for key in jss keys do
   if citationKeys.contains key then errors := addNew errors (field ++ ".keys") "duplicate" "citation key repeated in record"
   citationKeys := citationKeys.push key
  if !has d "reason" then errors := addNew errors (field ++ ".reason") "missing" "required reason"
  else if !(jf d "reason").getStr?.isOk || (trim (str d "reason")).isEmpty then errors := addNew errors (field ++ ".reason") "invalid" "nonempty reason required"
  if has d "passage" then
   if !(jf d "passage").getStr?.isOk || (trim (str d "passage")).isEmpty || !(arr input "passage").any (fun p => str p "kind" == "different" && str p "at" == str d "passage") then
    errors := addNew errors (field ++ ".passage") "invalid" "expected the at of a different passage"
 if !(arr routeInput "citation_departures").isEmpty && str routeInput "kind" != "modified" then
  errors := addNew errors "route.citation_departures" "route-conflict" "citation departures require modified route"
 let overlap := jf input "overlap"
 let overlaps := if overlap.getArr?.isOk then ja overlap else if has input "overlap" then #[overlap] else #[]
 for ov in overlaps do
  if !(#["states", "gives", "step", "equivalent"].contains (str ov "kind")) then errors := addNew errors "overlap.kind" "invalid" "unknown overlap kind"
  if has ov "row_digest" && !fullmatch "sha256:[0-9a-f]{16}" (str ov "row_digest") then
   errors := addNew errors "overlap.row_digest" "invalid" "invalid row digest"
  if str ov "kind" == "step" && !has ov "note" then errors := addNew errors "overlap.note" "missing" "step needs note"
  if (#[str ov "rule"] ++ strs ov "also").any (hasMatch "\\s" ·) then errors := addNew errors "overlap.rule" "invalid" "rule must be one name"
 let visible := overlaps.filter (fun ov => str ov "kind" != "equivalent")
 if has input "overlap" && visible.size != 1 then errors := addNew errors "overlap" "invalid" "expected exactly one non-equivalent overlap"
 if !errors.isEmpty then throw errors
 let mut record := if has input "overlap" then put input "overlap" visible[0]! else input
 -- R658.4 (render-r2b): the `equivalent` rows are kept beside the one the page words, for its Overlap row and the
 -- book's summary, which name them
 let equivalents := overlaps.filter (fun ov => str ov "kind" == "equivalent")
 if !equivalents.isEmpty then record := put record "equivalent" (.arr equivalents)
 let mut st := jf record "statement"
 for k in #["hypotheses", "omitted", "companions"] do if !has st k then st := put st k (.arr #[])
 record := put record "statement" st
 for k in #["passage", "idle"] do if !has record k then record := put record k (.arr #[])
 if has record "coverage" then
  let mut c := jf record "coverage"
  for k in #["checked", "explains", "text_only"] do if !has c k then c := put c k (.arr #[])
  record := put record "coverage" c
 let rv := jf record "review"
 if !has rv "items" then record := put record "review" (put rv "items" (obj #[]))
 let route := jf record "route"
 let scope := str st "scope"
 -- Each assertion appends its own stable cause; report all independent faults.
 let add := fun (es : Array Cause) (field condition message : String) => es.push {anchor := path ++ "." ++ field, condition, message}
 if !(#["full", "restricted", "partial"].contains scope) then errors := add errors "statement.scope" "invalid" "unknown scope"
 for (k, limit) in #[("note", 160), ("short", 70), ("reading", 120)] do
  let v := str st k
  if v.length > limit || contains v "\n" then errors := add errors ("statement." ++ k) "invalid" "length or line limit"
  if k != "note" && (trim v).endsWith "." then errors := add errors ("statement." ++ k) "full-stop" "clause must omit full stop"
 if scope != "full" && (str st "note" == "" || str st "short" == "") then errors := add errors "statement" "missing-explanation" "restricted or partial needs note and short"
 if scope == "full" && (!(arr st "hypotheses").isEmpty || !(arr st "omitted").isEmpty) then errors := add errors "statement.scope" "contradiction" "whole cannot omit or add hypotheses"
 if scope == "restricted" && ((arr st "hypotheses").isEmpty || !(arr st "omitted").isEmpty) then errors := add errors "statement.hypotheses" "invalid" "restricted needs hypotheses and no omissions"
 if scope == "partial" && ((arr st "omitted").isEmpty || !has record "coverage") then errors := add errors "statement.omitted" "invalid" "partial needs omitted clauses and coverage"
 for q in strs st "omitted" do
  if !(contains (plain h.enunciation) (plain q) || h.proof.any (fun p => porism p && contains (plain p) (plain q))) then errors := add errors "statement.omitted" "not-quoted" q
 for c in strs st "companions" do
  let r := parseRef c
  if r.kind != "companion" || r.parent != s!"{book}.{n}" then errors := add errors "statement.companions" "invalid" c
 for c in strs st "by_companion" do
  if !c.startsWith s!"Prop{n}." || !(strs st "companions").contains (s!"{book}.{n} " ++ drop c (s!"Prop{n}.").length) then errors := add errors "statement.by_companion" "invalid" c
 if !(arr st "by_companion").isEmpty && scope != "full" then errors := add errors "statement.by_companion" "scope" "requires full scope"
 if has st "reading" && (scope != "full" || !has st "note") then errors := add errors "statement.reading" "invalid" "reading needs whole statement and note"
 for k in #["short", "reading"] do
  let v := str st k
  if v.toList.head?.any Fidelity.upper && (k == "reading" || !hasMatch "^[A-Z]{2}|^[A-Z]\\b|^Euclid" v) then errors := add errors ("statement." ++ k) "case" "clause must begin with small letter"
 if has st "fingerprint" && !fullmatch "sha256:[0-9a-f]{16}" (str st "fingerprint") then errors := add errors "statement.fingerprint" "invalid" "invalid fingerprint"
 if !(#["euclid", "modified", "alternative"].contains (str route "kind")) then errors := add errors "route.kind" "invalid" "unknown route"
 if str route "kind" != "euclid" && !has route "note" then errors := add errors "route.note" "missing" "changed route needs note"
 if has record "representation" then
  let tags := strs (jf record "representation") "tags"
  if tags.isEmpty || unique tags != tags then errors := add errors "representation.tags" "invalid" "nonempty distinct tags"
  for t in tags do
   if !has terms t || (str (jf terms t) "kind" == "scope" && scope == "full") then errors := add errors ("representation.tags." ++ t) "invalid" "unknown tag or narrowing tag on whole scope"
 if has record "overlap" then
  let ov := jf record "overlap"
  if !(#["states", "gives", "step"].contains (str ov "kind")) then errors := add errors "overlap.kind" "invalid" "unknown overlap kind"
  if str ov "kind" == "step" && !has ov "note" then errors := add errors "overlap.note" "missing" "step needs note"
  if (#[str ov "rule"] ++ strs ov "also").any (hasMatch "\\s" ·) then errors := add errors "overlap.rule" "invalid" "rule must be one name"
 let proof := plain (txt h.proof " ")
 if has record "coverage" then
  let cov := jf record "coverage"
  if (#["checked", "explains", "text_only"].all fun k => (arr cov k).isEmpty) then errors := add errors "coverage" "empty" "empty clause map"
  for q in strs cov "text_only" do
   if !(contains proof (plain q) || contains (plain h.enunciation) (plain q)) then errors := add errors "coverage.text_only" "not-quoted" q
 let fig := jf record "figure"
 if has record "figure" then
  if !has fig "case" && !has fig "note" then errors := add errors "figure" "empty" "figure needs case or note"
  if (truth (jf fig "every_case") || truth (jf fig "some_cases")) && !has fig "case" then errors := add errors "figure.case" "missing" "cases need caption"
  if truth (jf fig "some_cases") && !has fig "note" then errors := add errors "figure.note" "missing" "some cases need note"
  if has fig "every_case" && has fig "some_cases" then errors := add errors "figure" "conflicting-cases" "alternative case fields"
 for sec in #["passage", "idle"] do
  let mut seen : Array String := #[]
  for p in arr record sec do
   let at_ := plain (str p "at")
   let anchor := sec ++ "." ++ digest12 at_
   let quote := Fidelity.jsonQuote (str p "at")
   if ((proof.splitOn at_).length-1) != 1 then errors := add errors anchor "not-unique-quote" s!"quote {quote} must occur once in heath/{book}/{pad n}.md"
   if seen.contains at_ then errors := add errors anchor "duplicate" s!"duplicate passage {quote}"
   seen := seen.push at_
   if sec == "passage" then
    let kind := str p "kind"
    if !(#["carried", "helper", "grouped", "case", "given", "different", "unformalized"].contains kind) then errors := add errors (anchor ++ ".kind") "invalid" "unknown passage kind"
    if kind != "carried" && !has p "note" then errors := add errors (anchor ++ ".note") "missing" "passage needs note"
    if kind == "helper" && !has p "helper" then errors := add errors (anchor ++ ".helper") "missing" "helper needs name"
    if kind == "different" && str route "kind" == "euclid" then errors := add errors (anchor ++ ".kind") "route-conflict" "different passage changes route"
    if hasMatch "\\s" (str p "helper") then errors := add errors (anchor ++ ".helper") "invalid" "helper is one name"
   else
    if has p "uncarried" && jf p "uncarried" != .bool true then errors := add errors (anchor ++ ".uncarried") "invalid" "true or absent"
    if (strs p "calls").isEmpty || (strs p "calls").any (fun c => !fullmatch "Postulate [12] for [^\\s,;]+(?: [^\\s,;]+)*" c) then errors := add errors (anchor ++ ".calls") "invalid" "expected postulate calls"
 let drawn := (arr record "idle").flatMap fun p => (strs p "calls").map fun c => (c.splitOn " for ")[1]?.getD ""
 if strs record "eye" != drawn then errors := add errors "eye" "mismatch" "eye must list idle calls in order"
 if !(#["exceptions", "full"].contains (str rv "stage")) then errors := add errors "review.stage" "invalid" "unknown stage"
 for k in #["commit", "read", "lean", "text", "page", "lemmas", "verdict", "read_lean"] do
  if has rv k && !(fullmatch (if k == "commit" || k == "read" then "[0-9a-f]{7,40}" else "sha256:[0-9a-f]{16}") (str rv k)) then errors := add errors ("review." ++ k) "invalid" "invalid stamp"
 if has rv "read" != has rv "read_lean" then errors := add errors "review.read" "unpaired" "read and read_lean go together"
 if str rv "stage" == "full" && (!has rv "run" || !contains (str rv "reviewer") ",") then errors := add errors "review.run" "missing-role" "full review needs run and reviewer role"
 let unread := strs rv "unread"
 if unique unread != unread || unread.any (fun k => !(#["page", "lemmas"].contains k) || !has rv k) then errors := add errors "review.unread" "invalid" "unknown or duplicate stamp"
 for (k, v) in jp (jf rv "items") do
  if !fullmatch "[a-z][a-z0-9]*(?:-[a-z0-9]+)*" k || !(#["pass", "fail", "n/a"].contains (js v)) then errors := add errors ("review.items." ++ k) "invalid" "invalid item or verdict"
 if !errors.isEmpty then throw errors
 return record

structure Inputs where
 document : Json
 facts : Json
 docs : Json := .null
 records : Json := .null
 terms : Json := .null
 heath : Array (String × Heath) := #[]
 code : Array (String × String) := #[]
 sources : Array (String × String) := #[]
 publishedBooks : Option (Array String) := none
 sharedUsers : Option Json := none
 deriving Inhabited

def stepBook (s : Json) : String :=
 let path := str s "file"
 let b := (rx "^Elements/Book([IVX]+)/" path)[0]?.map (group path · "1") |>.getD ""
 if books.any (·.1 == b) then b else ""

/-- R597: a step belongs to the book whose files prove it. Keep its complete
    caller metadata, even when only unpublished entries call it. No later-book
    source file is needed to read these labels from facts.json. -/
def releaseDocument (doc : Json) (scope : Array String) : Json := Id.run do
 let entries := (arr doc "propositions").filter (fun p => scope.contains (parseRef (str p "ref")).book)
 let belongs := fun s => scope.contains (stepBook s) || (stepBook s).isEmpty
 let mut steps := obj ((jp (jf doc "shared_steps_through")).filter (fun (_,s) => belongs s))
 for p in arr doc "propositions" do
  for s in arr p "shared_steps" do
   if belongs s && !has steps (str s "name") then
    steps := put steps (str s "name") (put s "axioms" (jf (jf doc "shared_step_axioms") (str s "name")))
 let names := (jp steps).map (·.1)
 let mut out := put doc "propositions" (.arr entries)
 out := put out "shared_steps_through" steps
 out := put out "shared_step_axioms" (obj ((jp (jf doc "shared_step_axioms")).filter (fun (name,_) => names.contains name)))
 out := put out "step_calls" (obj ((jp (jf doc "step_calls")).filterMap fun (caller,called) =>
  let kept := (jss called).filter names.contains
  if kept.isEmpty then none else some (caller, toJson kept)))
 return out

def Inputs.text (i : Inputs) (path : String) : String := (i.sources.find? (·.1 == path)).map (·.2) |>.getD ""
def Inputs.heathAt (i : Inputs) (b : String) (n : Nat) : Heath := (i.heath.find? (·.1 == s!"{b}.{n}")).map (·.2) |>.getD default

def documented (src code pattern : String) (comments : Array (Nat × Nat)) : Array (Nat × Nat × Nat × Nat) := Id.run do
 let mut out := #[]
 for (a, b) in comments do
  if slice src a (a+3) != "/--" || slice src (b-2) b != "-/" || b-a < 5 then continue
  let tail := drop code b
  for m in (rx ("^\\s*(" ++ pattern ++ ")") tail).extract 0 1 do
   let kw := b + ((m.group? "1").map (·.1) |>.getD 0)
   if comments.any (fun (c, _) => b <= c && c < kw && (slice src c (c+3) == "/--" || slice src c (c+3) == "/-!")) then continue
   out := out.push (a, b, kw, b+m.stop)
 return out

/-- Validate every field read while projecting a release. X03 also applies this
    to the declared facts before replacing them with its fresh facts. -/
def validateReleaseFields (doc : Json) (scope : Array String) : M Unit := do
  requireObject doc "facts.json"
  requireArray (← required doc "propositions" "facts.json") "facts.json.propositions"
  validateFactRefs (jf doc "propositions")
  for field in #["shared_step_axioms", "shared_steps_through", "step_calls"] do
   requireObject (← required doc field "facts.json") ("facts.json." ++ field)
  -- R597 reads the complete incoming caller index across books. Its edge
  -- lists must be typed before filtering can turn a malformed list into [].
  for (name,called) in jp (jf doc "step_calls") do
   stringList called ("facts.json.step_calls." ++ name)
  for p in arr doc "propositions" do
   validateSharedSites p
   if scope.contains (parseRef (str p "ref")).book then
    for s in arr p "shared_steps" do
     let book := stepBook s
     if !book.isEmpty && !scope.contains book then
      badAt ("facts.json." ++ str p "ref" ++ ".shared_steps") "unpublished-step"
       ("published entry calls a step proved outside its scope: " ++ str s "name")
def loadInputs (unit : Option Nat := none) (graphOnly : Bool := false) (selectedBooks : Array String := books.map (·.1)) (releaseOnly : Bool := false) (releaseScope : Array String := #["I"]) (sourceListings : Bool := true) : M Inputs := do
 validateUnits
 -- Publication is a caller parameter. No member of the unit manifest controls it.
 let selectedBooks := if releaseOnly then releaseScope else selectedBooks
 let doc ← loadJson "facts.json"
 -- Check container presence before projection, so projection cannot manufacture
 -- a missing required field as an empty object or array.
 if releaseOnly then validateReleaseFields doc selectedBooks
 let allUsers := stepUsers (obj ((arr doc "propositions").map fun p => (str p "ref", p)))
 let doc := if releaseOnly then releaseDocument doc selectedBooks else doc
 validateFacts doc (if releaseOnly then selectedBooks else #["I"]) releaseOnly
 let facts := obj ((arr doc "propositions").map fun p => (str p "ref", p))
 let mut input : Inputs := {
  document := doc
  facts := facts
  publishedBooks := if releaseOnly then some selectedBooks else none
  sharedUsers := if releaseOnly then some allUsers else none}
 let mut errors : Array Cause := #[]
 let mut terms := Json.null
 if !graphOnly then
  match ← attempt (do validateTerms (← loadToml "review/terms.toml")) with
  | .ok t => terms := t
  | .error es => errors := errors ++ es
 input := {input with terms}
 for (book, count) in books do
  if !selectedBooks.contains book then continue
  for n in [1:count+1] do
   if unit.isSome && (book != "I" || unit != some n) then continue
   match ← attempt (readHeath book n) with
   | .error es => errors := errors ++ es
   | .ok h =>
    input := {input with heath := input.heath.push (s!"{book}.{n}", h)}
    if !graphOnly then
     let p := s!"review/{book}/{pad n}.toml"
     let action := do
      let present ← guarded p true
      if !present then
       if book == "I" then badAt p "missing" "required Book I record"
       else return Json.null
      validateRecord (← loadToml p) book n h terms
     match ← attempt action with
     | .ok r => input := {input with records := put input.records s!"{book}.{n}" r}
     | .error es => errors := errors ++ es
 if !graphOnly && sourceListings then
  -- Facts carry the defining module of each axiom. Require each actual source
  -- once, and distinguish an absent file from a present undocumented axiom.
  let entries := (jp facts).filter fun (ref,_) => unit.isNone || (parseRef ref).parent == s!"I.{unit.getD 0}"
  let needed := unique (entries.flatMap fun (_,p) => strs p "axioms")
  let modules ← required doc "axiom_modules" "facts.json"
  requireObject modules "facts.json.axiom_modules"
  let mut failedFiles : Array String := #[]
  let mut axiomFiles : Array (String × String) := #[]
  for ax in needed do
   let module ← required modules ax "facts.json.axiom_modules"
   requireString module ("facts.json.axiom_modules." ++ ax)
   if !fullmatch "Elements\\.Foundations(?:\\.[A-Za-z_][A-Za-z0-9_]*)+" (js module) then
    badAt ("facts.json.axiom_modules." ++ ax) "invalid" "expected a Foundations module"
   axiomFiles := axiomFiles.push (ax,(js module).replace "." "/" ++ ".lean")
  for path in unique (axiomFiles.map (·.2)) do
   match ← attempt (readInput path) with
   | .ok _ => pure ()
   | .error es => errors := errors ++ es; failedFiles := failedFiles.push path
  -- Aggregate templates never list source code. Their only source requirement
  -- is axiom documentation; do not inventory the edition's book directories.
  let paths ← if releaseOnly then walk "Elements/Foundations" else walk "Elements"
  for path in paths.filter (·.endsWith ".lean") do
   let src ← readInput path
   let parsed ← scan src
   let code := String.ofList parsed.code.toList
   input := {input with code := input.code.push (path, code), sources := input.sources.push (path, src)}
   if path.startsWith "Elements/Foundations/" then
    let ns := (rx "^namespace Elements\\.(\\S+)" src 8)[0]?.map (group src · "1") |>.getD ""
    for (a, b, k, _) in documented src code "axiom\\s+[^\\s({]+" parsed.comments do
     let m := (rx "^axiom\\s+([^\\s({]+)" (drop code k))[0]?.getD default
     let name := (if ns.isEmpty then "" else ns ++ ".") ++ group (drop code k) m "1"
     let at_ := k + ((m.group? "1").map (·.1) |>.getD 0)
     input := {input with docs := put input.docs name (obj #[("doc", .str (normalize (slice src (a+3) (b-2)))), ("file", .str path), ("line", toJson ((slice src 0 at_).splitOn "\n").length)])}
  for (ax,path) in axiomFiles do
   if !failedFiles.contains path && !has input.docs ax then
    errors := errors.push {anchor := "axiom." ++ ax, condition := "undocumented", message := s!"no documented axiom {ax} in {path}"}
 if !errors.isEmpty then throw errors
 return input
end V1.Views
