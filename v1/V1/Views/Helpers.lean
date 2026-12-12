import Base
import Fidelity.Scan

/- Native data,  text and guarded input helpers. JSON is input data only; there is
   no embedded program,  instruction evaluator,  subprocess or dynamic dispatch. -/
namespace V1.Views
open Lean
def jf (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD .null
def js (j : Json) : String := j.getStr?.toOption.getD ""
def ja (j : Json) : Array Json := j.getArr?.toOption.getD #[]
def jp (j : Json) : Array (String × Json) := j.getObj?.toOption.map (·.toArray) |>.getD #[]
def jss (j : Json) : Array String := (ja j).map js
def has (j : Json) (k : String) : Bool := (j.getObjVal? k).isOk
def str (j : Json) (k : String) : String := js (jf j k)
def arr (j : Json) (k : String) : Array Json := ja (jf j k)
def strs (j : Json) (k : String) : Array String := jss (jf j k)
def truth (j : Json) : Bool := match j with
 | .null => false | .bool b => b | .str s => !s.isEmpty | .arr a => !a.isEmpty
 | .obj o => !o.isEmpty | .num n => n.toString != "0"
def put (j : Json) (k : String) (v : Json) : Json := Json.mkObj (((jp j).filter (·.1 != k)).toList ++ [(k, v)])
def obj (p : Array (String × Json)) : Json := Json.mkObj p.toList
def txt (a : Array String) (sep : String := "\n") : String := String.intercalate sep a.toList
def trim (s : String) : String := String.ofList ((s.toList.dropWhile Fidelity.ws).reverse.dropWhile Fidelity.ws).reverse
def slice (s : String) (i j : Nat) : String := Fidelity.slice (Fidelity.chars s) i j
def drop (s : String) (n : Nat) : String := String.ofList (s.toList.drop n)
def stripChars (s chars : String) : String := String.ofList ((s.toList.dropWhile (fun c => chars.contains c)).reverse.dropWhile (fun c => chars.contains c)).reverse
def rstrip (s chars : String) : String := String.ofList (s.toList.reverse.dropWhile (fun c => chars.contains c)).reverse
def lstrip (s chars : String) : String := String.ofList (s.toList.dropWhile (fun c => chars.contains c))
def contains (s t : String) : Bool := (s.splitOn t).length > 1
def normalize (s : String) : String := txt ((s.toList.foldl (fun (a : Array String) c =>
 if Fidelity.ws c then a.push "" else a.modify (a.size-1) (· ++ String.singleton c)) #[""]).filter (!·.isEmpty)) " "
def plain (s : String) : String := normalize (s.replace "*" "")
def digest12 (s : String) : String := String.ofList ((Base.Sha256.digest s.toUTF8).toList.take 12)
/-- Reversible token escaping also covers malformed user-provided field names.
    Quotes and whitespace belong in messages, never in the RED key token. -/
def keyToken (s : String) : String := String.join (s.toList.map fun c =>
 if c.isAlphanum || "/._-:".contains c then String.singleton c else "%" ++ toString c.toNat ++ "%")
def messageLine (s : String) : String := s.replace "\r" "\\r" |>.replace "\n" "\\n"
def orElse (s alt : String) : String := if s.isEmpty then alt else s
def unique [BEq α] (a : Array α) : Array α := a.foldl (fun r x => if r.contains x then r else r.push x) #[]
def sorted (a : Array String) : Array String := a.qsort (· < ·)
def pad (n : Nat) : String := (if n < 10 then "0" else "") ++ toString n
def numberWord (n : Nat) : String := (#["no", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"])[n]?.getD (toString n)
def plural (n : Nat) : String := if n == 1 then "" else "s"
def andList (a : Array String) : String := if a.size < 2 then a[0]?.getD "" else txt (a.pop) ", " ++ " and " ++ a.back!
def capitalize (s : String) : String := match s.toList with | [] => s | c::cs => String.ofList (c.toUpper::cs)
def cell (s : String) : String := (normalize s).replace "|" "\\|"
def clause (s : String) : String := rstrip (trim s) "."

def rx (pat s : String) (flags : Nat := 0) : Array Fidelity.Match :=
 match Fidelity.compileRX pat with
 | .ok e => Fidelity.findAll {expr := e,  flags := flags ||| 32} (Fidelity.chars s)
 | .error e => panic! s!"invalid internal regex {pat}: {e}"
def group (s : String) (m : Fidelity.Match) (k : String := "0") : String :=
 if k == "0" then slice s m.start m.stop else (m.group? k).map (fun (a, b) => slice s a b) |>.getD ""
def hasMatch (p s : String) : Bool := !(rx p s).isEmpty
def fullmatch (p s : String) : Bool := (rx p s).any fun m => m.start == 0 && m.stop == s.length
def rxSub (p : String) (f : Fidelity.Match → String) (s : String) (flags : Nat := 0) : String := Id.run do
 let mut out := ""; let mut pos := 0
 for m in rx p s flags do out := out ++ slice s pos m.start ++ f m; pos := m.stop
 return out ++ drop s pos
def escapeRX (s : String) : String := String.ofList (s.toList.flatMap fun c => if "\\.^$*+?{}[]|()".contains c then ['\\', c] else [c])
def findPos (s t : String) : Int := match (rx (escapeRX t) s)[0]? with | some m => m.start | none => -1

def books : Array (String × Nat) := #[("I", 48), ("II", 14), ("III", 37)]
structure Ref where
 book : String := ""
 n : Nat := 0
 kind : String := "proposition"
 name : String := ""
 deriving Inhabited,  BEq,  Repr
def parseRef (s : String) : Ref := Id.run do
 let m := (rx "([IVX]+)\\.\\s*(\\d+)(?:(?:,\\s*|\\s+)(Por\\.)|\\s+([A-Za-z_][\\w']*))?" s)[0]?.getD default
 return {book := group s m "1", n := (group s m "2").toNat?.getD 0, kind := if !(group s m "3").isEmpty then "porism" else if !(group s m "4").isEmpty then "companion" else "proposition", name := if !(group s m "3").isEmpty then "porism" else group s m "4"}
def Ref.parent (r : Ref) : String := s!"{r.book}.{r.n}"
def Ref.label (r : Ref) : String := r.parent ++ (if r.kind == "porism" then " Por." else if r.kind == "companion" then " " ++ r.name else "")
def Ref.anchor (r : Ref) : String := if r.kind == "proposition" then "" else "#" ++ r.name
def refKey (s : String) : Nat × Nat × Nat :=
 let r := parseRef s
 ((#["I", "II", "III", "IV", "V", "VI", "VII", "VIII", "IX", "X", "XI", "XII", "XIII"].findIdx? (· == r.book)).getD 99, r.n, if r.kind == "proposition" then 0 else if r.kind == "porism" then 1 else 2)
def refLess (a b : String) : Bool :=
 let x := refKey a; let y := refKey b
 x.1 < y.1 || (x.1 == y.1 && (x.2.1 < y.2.1 || (x.2.1 == y.2.1 && x.2.2 < y.2.2)))
def sortRefs (xs : Array String) : Array String := xs.qsort fun a b => refLess a b || (refKey a == refKey b && a < b)
def propLink (s book : String) : String :=
 let r := parseRef s
 s!"[{r.label}]({if r.book == book then "" else "../" ++ r.book ++ "/"}{pad r.n}.md{r.anchor})"
def entryLink (s : String) : String :=
 let r := parseRef s
 s!"[{s}](book/{r.book}/{pad r.n}.md{r.anchor})"
def stepName (s book : String) : String := if s.startsWith ("Book" ++ book ++ ".") then drop s (book.length+5) else s
/-- Natural comparison keeps digit runs numeric and compares sequence prefixes first. -/
def naturalLess (s t : String) : Bool := Id.run do
 let a := (rx "\\d+|\\D+" s).map (group s ·)
 let b := (rx "\\d+|\\D+" t).map (group t ·)
 for (x, y) in a.zip b do
  if x == y then continue
  if let some nx := x.toNat? then
   if let some ny := y.toNat? then return nx < ny
  return x < y
 return a.size < b.size

structure Cause where
 anchor : String
 condition : String
 message : String
 deriving Inhabited,  Repr
structure Context where
 root : System.FilePath := "."
 deps : Array String := #[]
 cache : Std.HashMap String String := {}
 deriving Inhabited
abbrev M := ExceptT (Array Cause) (StateT Context IO)
def badAt (anchor condition message : String) : M α := throw #[{anchor, condition, message}]
def bad (s : String) : M α := badAt "render" "invalid" s
def observe (s : String) : M Unit := modify fun c => {c with deps := unique (c.deps.push s)}
def attempt (m : M α) : M (Except (Array Cause) α) := try return .ok (← m) catch es => return .error es

def ioOutcome (action : IO α) : IO (Except IO.Error α) :=
 try return .ok (← action) catch e => return .error e

def ioAt (path condition : String) (action : IO α) : M α := do
 match ← ioOutcome action with
 | .ok value => return value
 | .error _ => badAt path condition "cannot access input"

def guarded (p : String) (optional : Bool := false) : M Bool := do
 if ← IO.checkCanceled then badAt "generator" "cancelled" "native render cancelled"
 if (System.FilePath.mk p).isAbsolute || (p.splitOn "/").contains ".." then badAt p "escape" "path escapes tree"
 observe p
 let mut path := (← get).root
 for x in (System.FilePath.mk p).components do
  path := path / x
  let result ← ioOutcome path.symlinkMetadata
  let md ← match result with
   | .ok md => pure md
   | .error (.noFileOrDirectory ..) => if optional then return false else badAt p "missing" "required input absent"
   | .error _ => badAt p "unreadable" "cannot inspect input"
  if md.type == .symlink then badAt p "symlink" "symlink input"
 return true

def readInput (p : String) (universal : Bool := true) : M String := do
 let _ ← guarded p
 if universal then
  if let some s := (← get).cache[p]? then return s
 let bytes ← ioAt p "unreadable" (IO.FS.readBinFile ((← get).root / p))
 let some s := String.fromUTF8? bytes | badAt p "invalid-utf8" "invalid UTF-8"
 if s.isEmpty then badAt p "empty" "empty input"
 let s := if universal then Fidelity.universal s else s
 if universal then modify fun c => {c with cache := c.cache.insert p s}
 return s

def optionalText (p : String) : M (Option String) := do
 if ← guarded p true then return some (← readInput p) else return none
partial def walk (p : String) : M (Array String) := do
 let _ ← guarded p
 observe (p ++ "/")
 let es ← ioAt p "unreadable" ((← get).root / p).readDir
 let mut out := #[]
 for e in es do
  let name := p ++ "/" ++ e.fileName
  let md ← ioAt name "unreadable" e.path.symlinkMetadata
  if md.type == .symlink then badAt name "symlink" "source symlink"
  if md.type == .dir then out := out ++ (← walk name)
  else if md.type == .file then out := out.push name
 return sorted out

def loadJson (p : String) : M Json := do
 match Json.parse (← readInput p) with
 | .ok j => return j
 | .error _ => badAt p "malformed-json" "malformed JSON"
partial def fromBase : Base.Value → Json
 | .null => .null | .bool b => .bool b | .str s => .str (Base.text s)
 | .int i => toJson i | .list a => .arr (a.map fromBase)
 | .dict p => obj (p.map fun (k, v) => (Base.text k, fromBase v))
 | _ => .null

def loadToml (p : String) : M Json := do
 let s ← readInput p
 match Base.Toml.loads (Base.str s) with
 | .ok j => return fromBase j
 | .error _ => badAt p "malformed-toml" "malformed TOML"
def scan (s : String) : M Fidelity.ScanResult :=
 match Fidelity.scan s with | .ok a => pure a | .error e => badAt "Lean-source" "malformed-lean" e

structure Heath where
 source : String
 enunciation : String
 proof : Array String
 bracketed : Bool
 deriving Inhabited

def readHeath (book : String) (n : Nat) : M Heath := do
 let path := s!"heath/{book}/{pad n}.md"
 let raw ← readInput path
 let clean := rxSub "<!--.*?-->" (fun _ => "") raw 16
 let paras := ((clean.splitOn "\n\n").toArray.map trim).filter fun p => !p.isEmpty && !p.startsWith "# "
 if paras.size < 2 then badAt path "truncated" "expected enunciation and proof"
 let lead := trim raw
 let source := if lead.startsWith "<!--" then trim (slice lead 4 (((rx "<!--.*?-->" lead 16)[0]?.map (·.stop) |>.getD 3)-3)) else ""
 return {source, enunciation := trim ((normalize paras[0]!).replace "*" ""), proof := (paras.extract 1 paras.size).map normalize, bracketed := (clean.splitOn "\n").any (·.startsWith "# [")}
def porism (s : String) : Bool := s.startsWith "PORISM." || s.startsWith "[PORISM."
def splitPorism (h : Heath) : Array String × Array String := (#[h.enunciation] ++ h.proof.filter (!porism ·), h.proof.filter porism)
structure Refs where
 props : Array String := #[]
 posts : Array String := #[]
 defs : Array String := #[]
 cns : Array String := #[]
 deriving Inhabited

def heathRefs (paras : Array String) (book : String) : Refs := Id.run do
 let mut r : Refs := {}
 for p in paras do
  for m in rx "\\[([^\\[\\]]*?)\\]" p do
   let inner := group p m "1"
   let parts := (rxSub "\\band\\b" (fun _ => ";") inner).splitOn ";"
   for part in parts do
    let part := normalize part
    for m in rx "^([IVX]+)\\.\\s*(\\d+)(,\\s*Por\\.)?$" part do
     r := {r with props := r.props.push ((group part m "1") ++ "." ++ toString ((group part m "2").toNat?.getD 0) ++ (if (group part m "3").isEmpty then "" else " Por."))}
    for m in rx "^(?:([IVX]+)\\.\\s*)?(Post\\.|Def\\.|C\\.\\s?N\\.)\\s*(\\d+)$" part do
     let k := (group part m "2").replace " " ""
     let num := toString ((group part m "3").toNat?.getD 0)
     if k == "Post." then r := {r with posts := r.posts.push num}
     else if k == "C.N." then r := {r with cns := r.cns.push num}
     else r := {r with defs := r.defs.push ((orElse (group part m "1") book) ++ "." ++ num)}
 return {props := sortRefs (unique r.props),  posts := (unique r.posts).qsort (fun a b => a.toNat! < b.toNat!), cns := (unique r.cns).qsort (fun a b => a.toNat! < b.toNat!), defs := (unique r.defs).qsort fun a b =>
   let x := (parseRef a).book == book; let y := (parseRef b).book == book
   if x != y then x else refLess a b}

def heathRefsText (r : Refs) (book : String) : String :=
 txt ((#[(txt (r.props.map (propLink · book)) ", ")] ++ (#[("Post.", r.posts), ("Def.", r.defs), ("C.N.", r.cns)]).filterMap (fun (k, a) => if a.isEmpty then none else some (k ++ " " ++ txt a ", "))).filter (!·.isEmpty)) "; "
def romanList (names : Array String) (pre : String) : String := txt ((names.qsort naturalLess).map (·.replace pre "")) ", "
def definitionList (names : Array String) : String := txt ((names.qsort naturalLess).map fun n => "Def. I." ++ n.replace "Definition" "") ", "
def axiomGroups (p : Json) : Array String × Array String × Array String × Array String :=
 let a := strs p "axioms"
 (a.filter (·.startsWith "Postulate"), a.filter (·.startsWith "Definition"), a.filter (·.startsWith "Tacit."), a.filter fun x => !(#["Postulate", "Definition", "Tacit."].any (fun pre => x.startsWith pre)))
def attachedEntries (p facts : Json) : Array Json := (strs p "attached").map (jf facts ·)
def attachedLabel (p : Json) : String := let r := parseRef (str p "ref"); if r.kind == "porism" then "Porism" else s!"`Prop{r.n}.{r.name}`"
def attachedMark (p : Json) : String := if attachedLabel p == "Porism" then "porism" else attachedLabel p
def keepsArea (p : Json) : Bool := (strs p "axioms").contains "Tacit.superposition"
def stepUsers (facts : Json) : Json := Id.run do
 let mut out := Json.mkObj []
 for (_, p) in jp facts do
  for s in arr p "shared_steps" do
   let name := str s "name"
   out := put out name (toJson (unique ((strs out name).push (str p "ref"))))
 return out

def rulesSummary (names : Array String) : String := Id.run do
 let posts := names.filter (·.startsWith "Postulate")
 let defs := names.filter (·.startsWith "Definition")
 let tacit := names.filter (·.startsWith "Tacit.")
 let other := names.size - posts.size - defs.size - tacit.size
 let mut parts := #[]
 if !posts.isEmpty then parts := parts.push ((if posts.size == 1 then "Postulate " else "Postulates ") ++ andList ((romanList posts "Postulate").splitOn ", " |>.toArray))
 if !defs.isEmpty then parts := parts.push (andList ((definitionList defs).splitOn ", " |>.toArray))
 if !tacit.isEmpty then parts := parts.push s!"{tacit.size} tacit rule{plural tacit.size}"
 if other > 0 then parts := parts.push s!"{other} other axiom{plural other}"
 return orElse (txt parts "; ") "none"

def pageAttributionLine := "<!-- Generated by the page generator. Do not edit by hand. -->"
def certificateAttributionLine := "<!-- Generated by the certificate generator. Do not edit by hand. -->"
def graphAttributionLine := "<!-- Generated by the graph generator. Do not edit by hand. -->"
def generated := pageAttributionLine ++ "\n"
def commonNotionsTail := "The Common Notions are theorems in Lean (see [`CommonNotions.lean`](Elements/Foundations/CommonNotions.lean)), so `#print axioms` cannot see them; the walk that finds them goes everywhere `#print axioms` goes. Lean's own logical foundations (`propext`, `Classical.choice`, `Quot.sound`) are not Euclid's assumptions and are left out."
/-- Heath's sentence on the Arabic version's quotations of earlier propositions (vol. 1, p. 83), as he prints it,
    beginning "Such". The certificate's key and the graph's both quote it from here, so the two views carry it byte
    for byte alike (f1t-certkey: the graph had "such"). -/
def heathP83Quotation := "Such specific quotations of earlier propositions are rare in Euclid"

/-- The short titles of the pages, the index and the graph: this renderer is their only source. S11 (probe 2, round
    2; R655.3): I.33's keeps Heath's "in the same directions" (vol. 1, p. 322), without which equal parallels joined
    crosswise would be a counterexample. -/
def titlesI : Array String := #[
 "An equilateral triangle on a given straight line", "A straight line equal to a given one, placed at a given point", "A straight line equal to the less, cut off from the greater", "Two sides and the contained angle make the base equal", "In isosceles triangles the angles at the base are equal", "Equal angles are subtended by equal sides", "Equal straight lines cannot meet in another point", "Two sides and the base make the angles equal", "A given rectilineal angle, bisected", "A given finite straight line, bisected", "A straight line at right angles from a point on a given one", "A perpendicular straight line from a point not on a given one", "Angles on a straight line equal two right angles", "Angles equal to two right angles make a straight line", "Straight lines cutting one another make the vertical angles equal", "The exterior angle is greater than either opposite angle", "Two angles of a triangle are less than two right angles", "The greater side subtends the greater angle", "The greater angle is subtended by the greater side", "Two sides of a triangle are greater than the remaining one", "Straight lines within a triangle are less, their angle greater", "A triangle out of three given straight lines", "An angle equal to a given one, on a given straight line", "The greater angle has the greater base", "The greater base has the greater angle", "Two angles and one side make the remaining sides equal", "Equal alternate angles make parallels", "Equal exterior and interior angles make parallels", "Parallels make the alternate angles equal", "Parallels to the same straight line are parallel", "A straight line parallel to a given one, through a given point", "The three angles of a triangle equal two right angles", "Straight lines joining equal parallels in the same directions are equal and parallel", "In parallelograms the opposite sides and angles are equal", "Parallelograms on the same base and in the same parallels are equal", "Parallelograms on equal bases and in the same parallels are equal", "Triangles on the same base and in the same parallels are equal", "Triangles on equal bases and in the same parallels are equal", "Equal triangles on the same base and on the same side are in the same parallels", "Equal triangles on equal bases and on the same side are in the same parallels", "The parallelogram is double of the triangle", "A parallelogram equal to a given triangle, in a given angle", "In any parallelogram the complements are equal", "A parallelogram applied to a given straight line", "A parallelogram equal to a given rectilineal figure", "A square on a given straight line", "The square on the side subtending the right angle equals the other two", "If the square equals the other two, the angle is right"]

def titlesII : Array String := #[
 "The rectangle contained by two straight lines, one cut", "The rectangle contained by the whole and both segments", "The rectangle contained by the whole and one segment", "The squares on the whole and both segments", "The rectangle contained by the unequal segments", "The rectangle contained by the whole and the added straight line", "The squares on the whole and one segment", "Four times the rectangle contained by the whole and one segment", "The squares on the unequal segments", "The squares on the whole and the added straight line", "A straight line cut so that the rectangle equals the square", "The square on the side subtending the obtuse angle", "The square on the side subtending the acute angle", "A square equal to a given rectilineal figure"]

def titlesIII : Array String := #[
 "The centre of a given circle", "The straight line joining two points falls within the circle", "Through the centre, to bisect is to cut at right angles", "Straight lines not through the centre do not bisect one another", "Circles cutting one another do not have the same centre", "Circles touching one another do not have the same centre", "Straight lines falling from a point on a diameter", "Straight lines falling from a point outside a circle", "More than two equal straight lines fall only from the centre", "A circle does not cut a circle at more points than two", "The centres of circles touching internally", "The centres of circles touching externally", "A circle does not touch a circle at more points than one", "Equal straight lines are equally distant from the centre", "Of straight lines in a circle the diameter is greatest", "The straight line at right angles to a diameter from its extremity", "A straight line touching a given circle, from a given point", "The straight line from the centre is perpendicular to the tangent", "The centre is on the straight line at right angles to the tangent", "The angle at the centre is double of that at the circumference", "Angles in the same segment are equal", "Opposite angles of quadrilaterals in circles equal two right angles", "Similar segments on the same straight line cannot be unequal", "Similar segments on equal straight lines are equal", "The complete circle of a given segment", "Equal angles stand on equal circumferences", "Angles standing on equal circumferences are equal", "Equal straight lines cut off equal circumferences", "Equal circumferences are subtended by equal straight lines", "A given circumference, bisected", "The angle in the semicircle is right", "Angles with the tangent equal those in the alternate segments", "A segment admitting a given angle, on a given straight line", "A segment admitting a given angle, cut off from a given circle", "The rectangles contained by the segments are equal", "The rectangle equals the square on the tangent", "If the rectangle equals the square, the straight line touches"]

def titles (book : String) : Array String := if book == "I" then titlesI else if book == "II" then titlesII else titlesIII
end V1.Views
