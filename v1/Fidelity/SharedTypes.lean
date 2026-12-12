/-
Stoicheia.Types: the shared data types of the page generator's port.

THE CONTRACT BETWEEN BUILDERS. Types only: structures and inductive types, no logic.
Do not change this file; if it is wrong, say so in NOTES.md and go on.

Every type derives `ToJson`/`FromJson`. The JSON form of `Inputs` is the DIGEST:
piece A (readers) and piece L (Lean read as text) produce an `Inputs` from a tree;
pieces B, C and D are pure functions of an `Inputs`. In the digest
  * a map is an array of `[key, value]` pairs, in the source file's order;
  * an enumeration is its constructor's name (the source's spelling is in each doc comment);
  * an absent optional is `null`.
-/
import Lean.Data.Json

namespace Stoicheia
open Lean (ToJson FromJson)

/-- A map kept in the order of its source: an array of pairs. -/
abbrev Assoc (α : Type) := Array (String × α)

/-! ## facts.json (Certificate/FIELDS.md) -/

/-- `kind` of an entry: "proposition", "porism", "companion". -/
inductive EntryKind where
  | proposition | porism | companion
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

/-- `status`: "proved", "proved-pending" (`provedPending`), "sketched". -/
inductive Status where
  | proved | provedPending | sketched
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

/-- Where a declaration stands: `{"name", "line", "file"}`. -/
structure Site where
  name : String
  line : Nat
  file : String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- An entry of `shared_steps`; `bringsIn` is `brings_in`. -/
structure SharedStep where
  name : String
  line : Nat
  file : String
  bringsIn : Array String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- An entry of `cited_laws`; `constructionRules` is `construction_rules`. -/
structure CitedLaw where
  law : String
  proofs : Array Site
  constructionRules : Array String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- One entry of `propositions`. `parent` is `of`; `attached` is absent on porisms and
companions; `allAxioms` is `axioms`; `citedLaws` is empty where `cited_laws` is absent. -/
structure Entry where
  ref : String
  name : String
  kind : EntryKind
  parent : Option String
  status : Status
  statement : String
  enunciation : String
  attached : Option (Array String)
  allAxioms : Array String
  directAxioms : Array String
  ownAxioms : Array String
  commonNotions : Array String
  cites : Array String
  provedRules : Array String
  leanFoundations : Array String
  inherited : Assoc (Array Site)
  sharedSteps : Array SharedStep
  citedLaws : Array CitedLaw
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- facts.json, whole. `opaques` is `opaque`. Absent file: `Inputs.facts = none`. -/
structure Facts where
  leanVersion : String
  propositions : Array Entry
  axiomModules : Assoc String
  axiomTypes : Assoc String
  vocabulary : Assoc String
  opaques : Array String
  constructionRules : Array String
  provedRules : Assoc (Array String)
  provedRuleCites : Assoc (Array String)
  provedRuleFoundations : Assoc (Array String)
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-! ## review/<book>/NN.toml (review/SCHEMA.md), after validation, defaults filled in -/

/-- `[statement] scope`: "full", "restricted", "partial" (`inPart`). -/
inductive Scope where
  | full | restricted | inPart
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

/-- `[route] kind`: "euclid", "modified", "alternative". -/
inductive RouteKind where
  | euclid | modified | alternative
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

/-- `[[passage]] kind`: "carried", "helper", "grouped", "case" (`byCase`), "given",
"different", "unformalized". -/
inductive PassageKind where
  | carried | helper | grouped | byCase | given | different | unformalized
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

/-- `[overlap] kind`: "states", "gives", "step". -/
inductive OverlapKind where
  | states | gives | step
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

/-- `[review] stage`: "exceptions", "full". -/
inductive Stage where
  | exceptions | full
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

/-- A verdict of `[review.items]`: "pass", "fail", "n/a" (`notApplicable`). -/
inductive Verdict where
  | pass | fail | notApplicable
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

structure StatementSec where
  scope : Scope
  hypotheses : Array String
  omitted : Array String
  note : Option String
  short : Option String
  fingerprint : Option String
  companions : Array String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

structure RouteSec where
  kind : RouteKind
  note : Option String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

structure RepresentationSec where
  tags : Array String
  note : Option String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

structure OverlapSec where
  rule : String
  also : Option (Array String)
  kind : OverlapKind
  note : Option String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- `[coverage]`; `textOnly` is `text_only`. -/
structure CoverageSec where
  checked : Array String
  explains : Array String
  textOnly : Array String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- One `[[passage]]`; `atWords` is the key `at`. -/
structure Passage where
  atWords : String
  kind : PassageKind
  helper : Option String
  note : Option String
  unused : Option (Array String)
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- `[figure]`; `caseText` is `case`, `everyCase` is `every_case`, `someCases` is `some_cases`. -/
structure FigureSec where
  caseText : Option String
  everyCase : Option Bool
  someCases : Option Bool
  note : Option String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- `[review]`; `leanHash` is `lean`, `textHash` is `text`, `pageHash` is `page`. -/
structure ReviewSec where
  stage : Stage
  commit : Option String
  leanHash : Option String
  textHash : Option String
  pageHash : Option String
  reviewer : String
  run : Option String
  items : Assoc Verdict
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- A review record. `passage` is empty where the record has none. -/
structure Record where
  statement : StatementSec
  route : RouteSec
  representation : Option RepresentationSec
  overlap : Option OverlapSec
  coverage : Option CoverageSec
  passage : Array Passage
  figure : Option FigureSec
  review : ReviewSec
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- The record of one proposition (`ref` as "I.15"), or none where the file is absent;
with the stamps as they would be written NOW: `textHashNow`, the hash of what the record
says (none without a file), and `fingerprintNow`, the hash of the statements facts.json
prints for the proposition and its attached entries (none where facts.json lacks one).
A record is CURRENT when its `statement.fingerprint` is `fingerprintNow`, its
`review.textHash` is `textHashNow` and its `review.leanHash` is its `LeanProp.fileHash`. -/
structure RecordOf where
  ref : String
  record : Option Record
  textHashNow : Option String
  fingerprintNow : Option String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- `kind` of a tag in review/terms.toml: "scope", "representation". -/
inductive TagKind where
  | scope | representation
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

/-- `[tag.<name>]` of review/terms.toml, in the file's order. -/
structure Term where
  name : String
  kind : TagKind
  meaning : String
  badge : Option String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-! ## Heath's text, heath/<book>/NN.md -/

/-- One proposition's text: the source comment's inside, the enunciation without its
asterisks, the proof's paragraphs (each with its white space runs made one space), and
whether Heath brackets the whole proposition (a heading line that begins "# ["). -/
structure HeathText where
  book : String
  n : Nat
  source : String
  enunciation : String
  proof : Array String
  bracketed : Bool
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- A book: its name ("I"), how many propositions, and the pages' titles, 1 to count. -/
structure BookInfo where
  book : String
  count : Nat
  titles : Array String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-! ## docs/program.toml, checks/*.toml, Certificate/axioms.lock -/

/-- `outside = { score, by, commit }`; `reader` is `by`. -/
structure Outside where
  score : Int
  reader : String
  commit : String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- One `[<book>]` table of docs/program.toml, in the file's order. -/
structure ProgramRow where
  book : String
  stage : String
  tag : Option String
  release : Option String
  outside : Option Outside
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- One check of the registry, `checks/<NN>-<slug>.toml`, in the registry's order.
`command` is none when `empty`. -/
structure Check where
  path : String
  order : Int
  name : String
  job : String
  command : Option (Array String)
  empty : Bool
  section8 : String
  concurrent : Bool
  after : Array String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- Certificate/axioms.lock: its two tables, in the file's order. -/
structure Lock where
  axioms : Assoc String
  vocabulary : Assoc String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-! ## The Lean sources, read as text (piece L) -/

/-- The keyword of a declaration: "theorem" (`thm`), "lemma" (`lem`), "def" (`definition`),
"abbrev" (`abbreviation`), "structure" (`struct`), "inductive" (`induct`), "instance" (`inst`). -/
inductive DeclKeyword where
  | thm | lem | definition | abbreviation | struct | induct | inst
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

structure Decl where
  keyword : DeclKeyword
  name : String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- How a declaration after the theorem is used: by another file (`later`), by the page's
own proofs at any remove (`own`), or by neither (`beside`). -/
inductive UseKind where
  | later | own | beside
  deriving ToJson, FromJson, Repr, BEq, Inhabited, DecidableEq

/-- A proposition's Lean file, cut in three for its page, with what each part declares,
how each declaration after the theorem is used, every name the file declares (sorted,
no repeats), and the file's hash ("sha256:" and 16 hex digits). `present` false: no file. -/
structure LeanProp where
  book : String
  n : Nat
  present : Bool
  before : String
  main : String
  after : String
  beforeDecls : Array Decl
  afterDecls : Array Decl
  uses : Assoc UseKind
  declared : Array String
  fileHash : Option String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-- An axiom's docstring: its name as facts.json writes it, the docstring on one line,
the file and the line of the name. -/
structure AxiomDoc where
  name : String
  doc : String
  path : String
  line : Nat
  deriving ToJson, FromJson, Repr, BEq, Inhabited

structure LeanFacts where
  axiomDocs : Array AxiomDoc
  lawDocs : Assoc String
  props : Array LeanProp
  deriving ToJson, FromJson, Repr, BEq, Inhabited

/-! ## Everything a view is made from -/

/-- The inputs of every view. `texts`: the raw text of each other file a view reads, by
path from the root. `present`: the optional files that exist. `tracked`: the Markdown
files in git's index, in git's order. -/
structure Inputs where
  books : Array BookInfo
  facts : Option Facts
  records : Array RecordOf
  terms : Array Term
  heath : Array HeathText
  program : Array ProgramRow
  checks : Array Check
  lock : Lock
  lean : LeanFacts
  texts : Assoc String
  present : Array String
  tracked : Array String
  deriving ToJson, FromJson, Repr, BEq, Inhabited

end Stoicheia
