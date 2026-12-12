import V1.Views.Inputs
namespace V1.Views

def declarationPattern := "^(?:private\\s+)?(theorem|lemma|def|abbrev|structure|inductive|instance)\\s+([^\\s({:]+)"
def declarations (code : String) : Array (String × String) := (rx declarationPattern code 8).map fun m => (group code m "1",group code m "2")
def counted (ds : Array (String × String)) (proved : String := "lemma") (more : String := "") : String :=
 let defs := (ds.filter fun (k,_) => !(#["theorem","lemma"].contains k)).size
 andList ((#[(defs,"definition"),(ds.size-defs,proved)]).filterMap fun (n,w) => if n == 0 then none else some s!"{numberWord n} {more}{w}{plural n}")
structure LeanParts where
 before : String := ""
 main : String := ""
 after : String := ""
 beforeDecls : Array (String × String) := #[]
 afterDecls : Array (String × String) := #[]
 deriving Inhabited

def declarationEnd (src code : String) (after : Nat) (comments : Array (Nat × Nat)) : Nat := Id.run do
 let m := (rx "^(end |theorem |lemma |def |structure |@\\[)" (drop code after) 8)[0]?
 let mut end_ := m.map (fun m => after+m.start) |>.getD src.length
 for (i,_) in comments do
  if i >= end_ then break
  if i >= after && (i == 0 || slice src (i-1) i == "\n") && (slice src i (i+3) == "/--" || slice src i (i+3) == "/-!") then end_ := i; break
 return end_

def leanParts (src : String) (book : String) (n : Nat) : M LeanParts := do
 let parsed ← scan src
 let code := String.ofList parsed.code.toList
 let start := findPos src "open Tacit"
 let start := if start < 0 then 0 else start.toNat + 10
 let ends := rx (escapeRX s!"end Elements.Book{book}") src
 let end_ := ends.back?.map (·.start) |>.getD src.length
 let ds := documented src code s!"theorem Prop{n}\\s" parsed.comments
 if ds.isEmpty then return {main := stripChars (slice src start end_) "\n"}
 let (a,_,_,after) := ds[0]!
 let endMain := declarationEnd src code after parsed.comments
 let before := stripChars (slice src start a) "\n"
 let main := stripChars (slice src a endMain) "\n"
 let decls := declarations (slice code start a)
 return {before := if !before.isEmpty && decls.isEmpty then "" else before, main := if !before.isEmpty && decls.isEmpty then before ++ "\n\n" ++ main else main, after := stripChars (slice src endMain end_) "\n",beforeDecls := decls,afterDecls := declarations (slice code endMain end_)}

def rootNames (name : String) : Array String :=
 if !name.startsWith "_root_." then #[name] else
 let parts := (name.splitOn ".").toArray.extract 1 (name.splitOn ".").length
 let parts := if parts[0]? == some "Elements" then parts.extract 1 parts.size else parts
 (Array.range parts.size).map fun j => txt (parts.extract j parts.size) "."
def ownNames (name user : String) : Array String :=
 if name.startsWith "_root_." then rootNames name else
 let parts := (name.splitOn ".").toArray; let space := (user.splitOn ".").toArray.pop
 (Array.range parts.size).filterMap fun j => if parts.extract 0 j == space.extract 0 j then some (txt (parts.extract j parts.size) ".") else none

/-- Direct implementation of the reference's use boundaries and longer declarations. -/
def usesName (source : String) (names longer : Array String) : Bool := Id.run do
 let a := Fidelity.chars source
 for ai in [:names.size] do
  let name := names[ai]!
  if !contains source name then continue
  for i in [:a.size+1] do
   if !Fidelity.starts a i name then continue
   let mut begin_ := i
   if ai == 0 then
    while begin_ > 0 && Fidelity.ch a (begin_-1) == '.' do
     let mut j := begin_-1
     while j > 0 && Fidelity.word (Fidelity.ch a (j-1)) do j := j-1
     if j == begin_-1 then break
     begin_ := j
   if begin_ > 0 && (Fidelity.word (Fidelity.ch a (begin_-1)) || ".'".contains (Fidelity.ch a (begin_-1))) then continue
   let end_ := i+name.length; let after := Fidelity.ch a end_
   if Fidelity.word after || "'!?".contains after then continue
   let blocked := after == '.' && longer.any (fun rest => Fidelity.starts a (end_+1) rest && let c := Fidelity.ch a (end_+1+rest.length); !Fidelity.word c && !"'!?".contains c)
   if !blocked then return true
 return false

def commands (code : String) : Array (String × String) := Id.run do
 let ls := (code.splitOn "\n").toArray
 let mut out := #[]
 for i in [:ls.size] do
  let line := ls[i]! ++ (if i+1 < ls.size then "\n" else "")
  if out.isEmpty || (!(trim line).isEmpty) && !(line.toList.head?.any Fidelity.ws) then
   let name := (declarations line)[0]?.map (·.2) |>.getD ""
   out := out.push (name,line)
  else out := out.modify (out.size-1) fun (name,text) => (name,text ++ line)
 return out

def useKind (name own : String) (code : Array (String × String)) (declared proofs : Array String) : String := Id.run do
 let longer := declared.filterMap fun n => if n.startsWith (name ++ ".") then some (drop n (name.length+1)) else none
 if code.any (fun (p,s) => p != own && usesName s (rootNames name) longer) then return "later"
 let found := commands ((code.find? (·.1 == own)).map (·.2) |>.getD "")
 let mut seen := #[name]; let mut todo := #[name]
 while !todo.isEmpty do
  let current := todo.back!; todo := todo.pop
  let rests := declared.filterMap fun n => if n.startsWith (current ++ ".") then some (drop n (current.length+1)) else none
  for (user,source) in found do
   if user == current || !usesName source (ownNames current user) rests then continue
   if proofs.contains user then return "own"
   if !seen.contains user then seen := seen.push user; todo := todo.push user
 return "beside"

def codeNames (a : Array String) : String := andList (a.map fun x => s!"<code>{x}</code>")
/-- S10 (probe 2, round 2; R655.3): the anchors a companion's Lean gets, `<a name="sum"></a>`, but for those the page
    already carries. A record may anchor its own note to a companion (`<a id='sum'></a>`, I.45), and a link to the
    companion lands there, the first; a second anchor of the same name made two on I.30 and six on I.45. -/
def companionAnchors (comp taken : Array String) : String :=
 let names := (comp.map fun x => (x.splitOn ".")[1]?.getD "").filter (fun a => !taken.contains a)
 txt (names.map fun a => s!"<a name=\"{a}\"></a>") ""
def lineCount (s : String) : String := let n := (s.splitOn "\n").length; s!"{n} line{plural n}"
def foldLean (summary text : String) : Array String := #[s!"<details><summary>{summary}</summary>","","```lean",text,"```","","</details>",""]

def declarationText (src written : String) : M (Option String) := do
 let parsed ← scan src
 let code := String.ofList parsed.code.toList
 let ds := documented src code ("(?:theorem|lemma|def|abbrev)\\s+" ++ escapeRX written ++ "(?![\\w.'])") parsed.comments
 if let some (start,_,_,after) := ds[0]? then return some (stripChars (slice src start (declarationEnd src code after parsed.comments)) "\n")
 return none

def companionsElsewhere (book : String) (n : Nat) (companions : Array String) (parts : LeanParts) (i : Inputs) (taken : Array String := #[]) : M (Array String) := do
 let own := (parts.beforeDecls ++ parts.afterDecls).map (·.2)
 let missing := sorted (companions.filter (!own.contains ·))
 if missing.isEmpty then return #[]
 let mut where_ : Array (String × Array (String × String)) := #[]
 let mut found := #[]
 for (path,code) in i.code do
  if path == s!"Elements/Book{book}/Prop{pad n}.lean" then continue
  let declared := (declarations code).map fun (_,x) => (if x.startsWith s!"Book{book}." then drop x (book.length+5) else x,x)
  let mut xs := #[]
  for x in missing do
   if let some (_,written) := declared.find? (·.1 == x) then xs := xs.push (x,written); found := found.push x
  if !xs.isEmpty then where_ := where_.push (path,xs)
 if sorted (unique found) != missing then badAt s!"facts.json.{book}.{n}.attached" "missing-declaration" (txt (missing.filter (!found.contains ·)) ", ")
 let mut out := #[]
 for (path,decls) in where_ do
  let src := i.text path
  let mut shown := #[]
  for (x,w) in decls do
   let some text ← declarationText src w | badAt path "missing-docstring" x
   shown := shown.push (findPos src text,text)
  shown := shown.qsort (fun a b => a.1 < b.1)
  let text := txt (shown.map (·.2)) "\n\n"
  let comp := decls.map (·.1)
  let anchors := companionAnchors comp taken
  if !anchors.isEmpty then out := out ++ #[anchors,""]
  out := out ++ #[s!"Its companion{plural comp.size} {codeNames comp} {if comp.size == 1 then "is" else "are"} proved in another file, [`{path}`](../../{path}).",""]
  out := out ++ foldLean s!"The Lean of {codeNames comp} ({lineCount text})" text
 return out

def leanListing (book : String) (n : Nat) (i : Inputs) (taken : Array String := #[]) : M String := do
 let path := s!"Elements/Book{book}/Prop{pad n}.lean"
 let src := i.text path
 let src ← if src.isEmpty then readInput path else pure src
 let parts ← leanParts src book n
 let p := jf i.facts s!"{book}.{n}"
 let companions := (strs p "attached").filterMap fun s => let r := parseRef s; if r.kind == "companion" then some s!"Prop{n}.{r.name}" else none
 let mut out := #[]
 if !parts.before.isEmpty then out := out ++ foldLean s!"Before the theorem, {counted parts.beforeDecls}: {codeNames (parts.beforeDecls.map (·.2))} ({lineCount parts.before})" parts.before
 out := out ++ #["```lean",parts.main,"```",""]
 if !parts.after.isEmpty then
  let afterNames := parts.afterDecls.map (·.2)
  let por := afterNames.filter (· == s!"Prop{n}.porism")
  let comp := afterNames.filter companions.contains
  let rest := parts.afterDecls.filter fun (_,x) => !(por ++ comp).contains x
  let declared := unique (i.code.flatMap fun (_,s) => (declarations s).map (·.2))
  let proofs := #[s!"Prop{n}",s!"Prop{n}.porism"] ++ companions
  let kinds := rest.map fun (_,x) => (x,useKind x path i.code declared proofs)
  let mut what : Array (String × Nat) := #[]
  if !por.isEmpty then what := what.push (s!"its porism, {codeNames por}",por.size)
  if !comp.isEmpty then what := what.push (s!"its companion{plural comp.size}, {codeNames comp}",comp.size)
  for kind in #["later","own","beside"] do
   let ds := rest.filter fun (_,x) => (kinds.find? (·.1 == x)).map (·.2) == some kind
   if ds.isEmpty then continue
   let words := if kind == "later" then counted ds "theorem" (if por.isEmpty && comp.isEmpty then "" else "more ") ++ " later propositions use"
    else counted ds ++ (if kind == "own" then " for its own proofs" else " beside the proposition")
   what := what.push (words ++ ", " ++ codeNames (ds.map (·.2)),ds.size)
  let anchors := companionAnchors comp taken
  if !anchors.isEmpty then out := out ++ #[anchors,""]
  let clauses := what.map (·.1)
  let summary := if what.size > 1 && what.any (fun (_,n) => n > 1) then txt clauses.pop "; " ++ "; and " ++ clauses.back! else orElse (andList clauses) "more Lean"
  out := out ++ foldLean s!"After the theorem, {summary} ({lineCount parts.after})" parts.after
 out := out ++ (← companionsElsewhere book n companions parts i taken)
 return rstrip (txt out) "\n"
end V1.Views
