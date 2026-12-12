import Lean
import Elements

/-!
# ReleaseI: the conditions of the Book I release that Lean decides

Lean itself decides these conditions, on the built edition. For every Book I entry the certificate lists
(the 48 propositions, the porism, the companions) it asks, from Lean's own environment:

* `L2 entries`    the entry exists, and the set of Book I entries is the frozen set: none gone, and none
                  added before its statement is read and approved;
* `L3 proved`     no `sorryAx` beneath it (`Lean.collectAxioms`);
* `L4 admitted`   every axiom beneath it is one of the 42 that the contract admits (the closed list of what the
                  edition may assume), or one of Lean's three (`propext`, `Classical.choice`, `Quot.sound`);
                  Postulate 5 is absent beneath every entry of I.1-I.28 and I.31 (the propositions and
                  I.15's porism); only I.4 and I.8 may have a declaration in their region that
                  names `Tacit.superposition` directly in its type or value;
* `L5 home`       every axiom beneath it is declared in a module under `Elements.Foundations`;
* `L6 axiom-text` every axiom beneath it says what the contract admitted: its type prints as the contract's
                  `type` for it, so that no axiom changes unapproved;
* `L7 statement`  its statement prints as the frozen list holds it, so that no statement changes unapproved;
* `L8 words`      every word its statement reaches (Facts.lean's `vocabulary` walk) prints as at the frozen
                  tree, so no statement changes its meaning through a word (axioms.lock's own rule);
* `L9 books`      it is declared in a module of Book I, and neither that module nor anything it imports,
                  however indirectly, is a module of Book II or Book III; nothing beneath it comes from a
                  module outside `Elements`, `Init`, `Std` and `Lean`; and no module of Book I imports one of
                  Books II or III, since Book I is released first, alone, and rests on nothing of the later
                  books. Imports decide this, not a walk of constants in the joint environment: there an
                  equation lemma Lean realizes on demand (`segments.match_1.eq_2`) may be stored by the first
                  module that needed it, a module of Book II, though Book I's own copy was checked without it.
                  The walk's later-book constants are printed as NOTE lines, for the record. The region of
                  every entry of I.n (the proposition, its porism, its companions) also holds or meets no
                  `Elements.BookI.Prop<m>` or descendant with m > n; a private declaration counts by the name
                  its author wrote.

An entry's region follows declarations' types, values and constructors within modules under `Elements`,
stopping at toolchain modules and at every other proposition `Elements.BookI.Prop1` through `Prop48`.
Those propositions are met but not entered; their porisms, companions and auxiliary declarations are
entered normally. One region walk per entry supplies both checks. Missing required constants or unreadable
regions fail closed; NOTE lines before the summaries report on how many entries each new check ran, of how
many it applies to.

The conditions keep the release's numbering; L1, that the edition builds, is `lake build` itself. Run, from
the repository's root, after `lake build`:

    lake env lean Certificate/ReleaseI.lean

It prints one line a condition and entry, `RELEASE-I <cond> <ref> GREEN|RED <evidence>`, then a summary,
and then FAILS (an error, exit code 1) if any line is RED. The lists it compares with are generated from
the contract and the frozen tree into the region between the markers below; nothing in it is typed by hand.
`provenance` names the frozen tree the list of entries began from; the restatements and companions the
owner approved since are among its entries (I.1, I.5, I.11, I.32, I.43, I.47, I.48, `Prop11.euclid`
restated; five added), but for two companions retired on 5 December 2026: `Prop47.special`, deprecated
with its statement unchanged, and `Prop11.euclid`, now a deprecated alias of `Prop11`, which states it.
-/

open Lean

namespace ReleaseI

-- BEGIN GENERATED (gen_expected.py: do not edit by hand)
/-- Where the lists below come from (gen_expected.py). -/
def provenance : String := "contract CONTRACT.toml; frozen tree 4f051afe069a; facts facts.json (given)"

/-- The contract's admitted axioms (CONTRACT.toml [[lean]], kind axiom, decided and admissible, its
item decided): 42 names. -/
def admittedAxioms : List String := [
  "Definition15",
  "Postulate1",
  "Postulate2",
  "Postulate3",
  "Postulate4",
  "Postulate5",
  "Tacit.exists_point",
  "Tacit.exists_point_on_line",
  "Tacit.exists_point_inside_circle",
  "Tacit.line_unique",
  "Tacit.between_symm",
  "Tacit.not_between_of_between",
  "Tacit.between_cases",
  "Tacit.not_on_line_of_same_side",
  "Tacit.same_side_trans",
  "Tacit.pasch2",
  "Tacit.lines_meet_of_opposite_sides",
  "Tacit.line_circle_between",
  "Tacit.line_leaves_circle",
  "Tacit.circles_meet",
  "Tacit.circles_meet_same_side",
  "Tacit.len_add_of_between",
  "Tacit.angle_add_of_inside",
  "Tacit.area_add_of_between",
  "Tacit.on_line_of_area_eq_zero",
  "Tacit.add_assoc",
  "Tacit.add_comm",
  "Tacit.add_zero",
  "Tacit.lt_irrefl",
  "Tacit.lt_trans",
  "Tacit.lt_trichotomy",
  "Tacit.not_lt_zero",
  "Tacit.add_lt_add_right",
  "Tacit.len_eq_zero_iff",
  "Tacit.len_symm",
  "Tacit.angle_symm",
  "Tacit.angle_eq_of_same_rays",
  "Tacit.same_ray_of_angle_eq_zero",
  "Tacit.area_rotate",
  "Tacit.exists_centre",
  "Tacit.superposition",
  "Tacit.area_eq_zero_of_collinear"]

/-- The statement the contract holds for each axiom it names (its `type`), 42 rows. -/
def contractAxiomTypes : List (String × String) := [
  ("Definition15", "∀ {A B C : Elements.Point} {α : Elements.Circle}, Elements.Centre A α → Elements.OnCircle B α → Elements.OnCircle C α → Eq (Elements.len A B) (Elements.len A C)"),
  ("Postulate1", "∀ (A B : Elements.Point), Ne A B → Exists fun (L : Elements.Line) => And (Elements.OnLine A L) (Elements.OnLine B L)"),
  ("Postulate2", "∀ {B C : Elements.Point} {L : Elements.Line}, Elements.OnLine B L → Elements.OnLine C L → Ne B C → ∀ (avoid : List Elements.Point), Exists fun (A : Elements.Point) => And (Elements.OnLine A L) (And (Elements.Between B C A) (Not (Membership.mem avoid A)))"),
  ("Postulate3", "∀ (A B : Elements.Point), Ne A B → Exists fun (α : Elements.Circle) => And (Elements.Centre A α) (Elements.OnCircle B α)"),
  ("Postulate4", "∀ {A B C : Elements.Point}, Elements.IsRightAngle A B C → Eq (Elements.ang A B C) Elements.rightAngle"),
  ("Postulate5", "∀ {A B C D : Elements.Point} {L M N : Elements.Line}, Elements.OnLine A L → Elements.OnLine B L → Elements.OnLine B M → Elements.OnLine C M → Elements.OnLine C N → Elements.OnLine D N → Ne B C → Elements.SameSide A D M → LT.lt (HAdd.hAdd (Elements.ang A B C) (Elements.ang B C D)) (HAdd.hAdd Elements.rightAngle Elements.rightAngle) → Exists fun (E : Elements.Point) => And (Elements.OnLine E L) (And (Elements.OnLine E N) (Elements.SameSide E A M))"),
  ("Tacit.exists_point", "∀ (avoid : List Elements.Point), Exists fun (A : Elements.Point) => Not (Membership.mem avoid A)"),
  ("Tacit.exists_point_on_line", "∀ (L : Elements.Line) (avoid : List Elements.Point), Exists fun (A : Elements.Point) => And (Elements.OnLine A L) (Not (Membership.mem avoid A))"),
  ("Tacit.exists_point_inside_circle", "∀ (α : Elements.Circle) (avoid : List Elements.Point), Exists fun (A : Elements.Point) => And (Elements.InsideCircle A α) (Not (Membership.mem avoid A))"),
  ("Tacit.line_unique", "∀ {A B : Elements.Point} {L M : Elements.Line}, Ne A B → Elements.OnLine A L → Elements.OnLine B L → Elements.OnLine A M → Elements.OnLine B M → Eq L M"),
  ("Tacit.between_symm", "∀ {A B C : Elements.Point}, Elements.Between A B C → Elements.Between C B A"),
  ("Tacit.not_between_of_between", "∀ {A B C : Elements.Point}, Elements.Between A B C → Not (Elements.Between B A C)"),
  ("Tacit.between_cases", "∀ {A B C : Elements.Point} {L : Elements.Line}, Ne A B → Ne B C → Ne A C → Elements.OnLine A L → Elements.OnLine B L → Elements.OnLine C L → Or (Elements.Between A B C) (Or (Elements.Between B A C) (Elements.Between A C B))"),
  ("Tacit.not_on_line_of_same_side", "∀ {A B : Elements.Point} {L : Elements.Line}, Elements.SameSide A B L → Not (Elements.OnLine A L)"),
  ("Tacit.same_side_trans", "∀ {A B C : Elements.Point} {L : Elements.Line}, Elements.SameSide A B L → Elements.SameSide A C L → Elements.SameSide B C L"),
  ("Tacit.pasch2", "∀ {A B C : Elements.Point} {L : Elements.Line}, Elements.Between A B C → Elements.OnLine A L → Not (Elements.OnLine B L) → Elements.SameSide B C L"),
  ("Tacit.lines_meet_of_opposite_sides", "∀ {A B : Elements.Point} {L M : Elements.Line}, Elements.OppositeSides A B L → Elements.OnLine A M → Elements.OnLine B M → Elements.LinesMeet L M"),
  ("Tacit.line_circle_between", "∀ {B C : Elements.Point} {L : Elements.Line} {α : Elements.Circle}, Elements.InsideCircle B α → Elements.OnLine B L → Elements.OutsideCircle C α → Elements.OnLine C L → Exists fun (A : Elements.Point) => And (Elements.OnCircle A α) (And (Elements.OnLine A L) (Elements.Between B A C))"),
  ("Tacit.line_leaves_circle", "∀ {A B C : Elements.Point} {L : Elements.Line} {α : Elements.Circle}, Elements.InsideCircle B α → Elements.OnLine B L → Elements.OnLine C L → Elements.OnLine A L → Elements.Between C B A → Exists fun (D : Elements.Point) => And (Elements.OnLine D L) (And (Elements.Between C B D) (Not (Elements.InsideCircle D α)))"),
  ("Tacit.circles_meet", "∀ {A B : Elements.Point} {α β : Elements.Circle}, Elements.OnCircle A α → Elements.InsideCircle B α → Elements.InsideCircle A β → Elements.OnCircle B β → Elements.CirclesMeet α β"),
  ("Tacit.circles_meet_same_side", "∀ {α β : Elements.Circle} {B C D : Elements.Point} {L : Elements.Line}, Elements.CirclesMeet α β → Elements.Centre C α → Elements.Centre D β → Elements.OnLine C L → Elements.OnLine D L → Not (Elements.OnLine B L) → Exists fun (A : Elements.Point) => And (Elements.OnCircle A α) (And (Elements.OnCircle A β) (Elements.SameSide A B L))"),
  ("Tacit.len_add_of_between", "∀ {A B C : Elements.Point}, Elements.Between A B C → Eq (HAdd.hAdd (Elements.len A B) (Elements.len B C)) (Elements.len A C)"),
  ("Tacit.angle_add_of_inside", "∀ {A B C D : Elements.Point} {L M : Elements.Line}, Elements.OnLine A L → Elements.OnLine A M → Elements.OnLine B L → Elements.OnLine C M → Ne A B → Ne A C → Not (Elements.OnLine D L) → Not (Elements.OnLine D M) → Ne L M → Elements.SameSide B D M → Elements.SameSide C D L → Eq (Elements.ang B A C) (HAdd.hAdd (Elements.ang B A D) (Elements.ang D A C))"),
  ("Tacit.area_add_of_between", "∀ {A B C D : Elements.Point} {L : Elements.Line}, Elements.OnLine A L → Elements.OnLine B L → Elements.OnLine C L → Ne A B → Ne A C → Ne B C → Not (Elements.OnLine D L) → Elements.Between A C B → Eq (HAdd.hAdd (Elements.area A C D) (Elements.area D C B)) (Elements.area A D B)"),
  ("Tacit.on_line_of_area_eq_zero", "∀ {A B C : Elements.Point} {L : Elements.Line}, Elements.OnLine A L → Elements.OnLine B L → Ne A B → Eq (Elements.area A B C) 0 → Elements.OnLine C L"),
  ("Tacit.add_assoc", "∀ {k : Elements.Kind} (a b c : Elements.Magnitude k), Eq (HAdd.hAdd (HAdd.hAdd a b) c) (HAdd.hAdd a (HAdd.hAdd b c))"),
  ("Tacit.add_comm", "∀ {k : Elements.Kind} (a b : Elements.Magnitude k), Eq (HAdd.hAdd a b) (HAdd.hAdd b a)"),
  ("Tacit.add_zero", "∀ {k : Elements.Kind} (a : Elements.Magnitude k), Eq (HAdd.hAdd a 0) a"),
  ("Tacit.lt_irrefl", "∀ {k : Elements.Kind} (a : Elements.Magnitude k), Not (LT.lt a a)"),
  ("Tacit.lt_trans", "∀ {k : Elements.Kind} {a b c : Elements.Magnitude k}, LT.lt a b → LT.lt b c → LT.lt a c"),
  ("Tacit.lt_trichotomy", "∀ {k : Elements.Kind} (a b : Elements.Magnitude k), Or (LT.lt a b) (Or (Eq a b) (LT.lt b a))"),
  ("Tacit.not_lt_zero", "∀ {k : Elements.Kind} (a : Elements.Magnitude k), Not (LT.lt a 0)"),
  ("Tacit.add_lt_add_right", "∀ {k : Elements.Kind} {a b : Elements.Magnitude k} (c : Elements.Magnitude k), LT.lt a b → LT.lt (HAdd.hAdd a c) (HAdd.hAdd b c)"),
  ("Tacit.len_eq_zero_iff", "∀ (A B : Elements.Point), Iff (Eq (Elements.len A B) 0) (Eq A B)"),
  ("Tacit.len_symm", "∀ (A B : Elements.Point), Eq (Elements.len A B) (Elements.len B A)"),
  ("Tacit.angle_symm", "∀ {A B C : Elements.Point}, Ne A B → Ne C B → Eq (Elements.ang A B C) (Elements.ang C B A)"),
  ("Tacit.angle_eq_of_same_rays", "∀ {A B C : Elements.Point} {L M : Elements.Line} {B' C' : Elements.Point}, Elements.OnLine A L → Elements.OnLine B L → Elements.OnLine B' L → Elements.OnLine A M → Elements.OnLine C M → Elements.OnLine C' M → Ne B A → Ne B' A → Ne C A → Ne C' A → Not (Elements.Between B A B') → Not (Elements.Between C A C') → Eq (Elements.ang B A C) (Elements.ang B' A C')"),
  ("Tacit.same_ray_of_angle_eq_zero", "∀ {A B C : Elements.Point} {L : Elements.Line}, Ne A B → Ne A C → Elements.OnLine A L → Elements.OnLine B L → Eq (Elements.ang B A C) 0 → And (Elements.OnLine C L) (Not (Elements.Between B A C))"),
  ("Tacit.area_rotate", "∀ (A B C : Elements.Point), Eq (Elements.area A B C) (Elements.area C A B)"),
  ("Tacit.exists_centre", "∀ (α : Elements.Circle), Exists fun (O : Elements.Point) => Elements.Centre O α"),
  ("Tacit.superposition", "∀ {A B C D E F : Elements.Point} {L : Elements.Line} {k : Elements.Kind} {a b : Elements.Magnitude k}, Elements.Triangle A B C → Elements.OnLine D L → Elements.OnLine E L → Not (Elements.OnLine F L) → Eq (Elements.len D E) (Elements.len A B) → Eq (Elements.len F D) (Elements.len C A) → Or (Eq (Elements.ang E D F) (Elements.ang B A C)) (Eq (Elements.len E F) (Elements.len B C)) → (∀ (F' : Elements.Point), Elements.SameSide F' F L → Eq (Elements.len E F') (Elements.len B C) → Eq (Elements.len F' D) (Elements.len C A) → Eq (Elements.ang E D F') (Elements.ang B A C) → Eq (Elements.ang D F' E) (Elements.ang A C B) → Eq (Elements.ang F' E D) (Elements.ang C B A) → Eq (Elements.area A B C) (Elements.area D E F') → Eq a b) → Eq a b"),
  ("Tacit.area_eq_zero_of_collinear", "∀ {A B C : Elements.Point}, Elements.Collinear A B C → Eq (Elements.area A B C) 0")]

/-- Book I's entries at the frozen tree: (reference, Lean name, kind, statement), 65. -/
def frozenEntries : List (String × String × String × String) := [
  ("I.1", "Elements.BookI.Prop1", "proposition", "∀ (A B : Elements.Point), Ne A B → Exists fun (C : Elements.Point) => Elements.Equilateral A B C"),
  ("I.2", "Elements.BookI.Prop2", "proposition", "∀ (A B C : Elements.Point), Ne B C → Exists fun (L : Elements.Point) => Eq (Elements.len A L) (Elements.len B C)"),
  ("I.3", "Elements.BookI.Prop3", "proposition", "∀ {A B C₁ C₂ : Elements.Point}, Ne C₁ C₂ → LT.lt (Elements.len C₁ C₂) (Elements.len A B) → Exists fun (E : Elements.Point) => And (Elements.Between A E B) (Eq (Elements.len A E) (Elements.len C₁ C₂))"),
  ("I.4", "Elements.BookI.Prop4", "proposition", "∀ {A B C D E F : Elements.Point}, Elements.Triangle A B C → Elements.Triangle D E F → Eq (Elements.len A B) (Elements.len D E) → Eq (Elements.len A C) (Elements.len D F) → Eq (Elements.ang B A C) (Elements.ang E D F) → And (Eq (Elements.len B C) (Elements.len E F)) (And (Eq (Elements.area A B C) (Elements.area D E F)) (And (Eq (Elements.ang A B C) (Elements.ang D E F)) (Eq (Elements.ang A C B) (Elements.ang D F E))))"),
  ("I.5", "Elements.BookI.Prop5", "proposition", "∀ {A B C : Elements.Point}, Elements.Triangle A B C → Eq (Elements.len A B) (Elements.len A C) → And (Eq (Elements.ang A B C) (Elements.ang A C B)) (∀ {D E : Elements.Point}, Elements.Between A B D → Elements.Between A C E → Eq (Elements.ang C B D) (Elements.ang B C E))"),
  ("I.6", "Elements.BookI.Prop6", "proposition", "∀ {A B C : Elements.Point}, Elements.Triangle A B C → Eq (Elements.ang A B C) (Elements.ang A C B) → Eq (Elements.len A B) (Elements.len A C)"),
  ("I.7", "Elements.BookI.Prop7", "proposition", "∀ {A B C D : Elements.Point}, Elements.SameSideOf C D A B → Eq (Elements.len C A) (Elements.len D A) → Eq (Elements.len C B) (Elements.len D B) → Eq C D"),
  ("I.8", "Elements.BookI.Prop8", "proposition", "∀ {A B C D E F : Elements.Point}, Elements.Triangle A B C → Elements.Triangle D E F → Eq (Elements.len A B) (Elements.len D E) → Eq (Elements.len A C) (Elements.len D F) → Eq (Elements.len B C) (Elements.len E F) → Eq (Elements.ang B A C) (Elements.ang E D F)"),
  ("I.9", "Elements.BookI.Prop9", "proposition", "∀ {A B C : Elements.Point}, Elements.Triangle B A C → Exists fun (F : Elements.Point) => And (Elements.SameSideOf F C A B) (And (Elements.SameSideOf F B A C) (And (Eq (Elements.ang B A F) (Elements.ang F A C)) (Eq (HAdd.hAdd (Elements.ang B A F) (Elements.ang F A C)) (Elements.ang B A C))))"),
  ("I.10", "Elements.BookI.Prop10", "proposition", "∀ {A B : Elements.Point}, Ne A B → Exists fun (D : Elements.Point) => And (Elements.Between A D B) (Eq (Elements.len A D) (Elements.len D B))"),
  ("I.11", "Elements.BookI.Prop11", "proposition", "∀ {A B C : Elements.Point}, Ne A B → Elements.Collinear A B C → Exists fun (F : Elements.Point) => And (Not (Elements.Collinear A B F)) (∀ (P : Elements.Point), Elements.Collinear A B P → Ne P C → Eq (Elements.ang P C F) Elements.rightAngle)"),
  ("I.12", "Elements.BookI.Prop12", "proposition", "∀ {A B C : Elements.Point}, Ne A B → Not (Elements.Collinear A B C) → Exists fun (H : Elements.Point) => And (Elements.Collinear A B H) (∀ (P : Elements.Point), Elements.Collinear A B P → Ne P H → Eq (Elements.ang C H P) Elements.rightAngle)"),
  ("I.13", "Elements.BookI.Prop13", "proposition", "∀ {A B C D : Elements.Point}, Elements.Between C B D → Not (Elements.Collinear C D A) → Eq (HAdd.hAdd (Elements.ang C B A) (Elements.ang A B D)) (HAdd.hAdd Elements.rightAngle Elements.rightAngle)"),
  ("I.14", "Elements.BookI.Prop14", "proposition", "∀ {A B C D : Elements.Point}, Elements.OppositeSidesOf C D A B → Eq (HAdd.hAdd (Elements.ang A B C) (Elements.ang A B D)) (HAdd.hAdd Elements.rightAngle Elements.rightAngle) → Elements.Between C B D"),
  ("I.15", "Elements.BookI.Prop15", "proposition", "∀ {A B C D E : Elements.Point}, Elements.Between A E B → Elements.Between C E D → Not (Elements.Collinear A B C) → And (Eq (Elements.ang A E C) (Elements.ang D E B)) (Eq (Elements.ang C E B) (Elements.ang A E D))"),
  ("I.16", "Elements.BookI.Prop16", "proposition", "∀ {A B C D : Elements.Point}, Elements.Triangle A B C → Elements.Between B C D → And (LT.lt (Elements.ang C B A) (Elements.ang A C D)) (LT.lt (Elements.ang B A C) (Elements.ang A C D))"),
  ("I.17", "Elements.BookI.Prop17", "proposition", "∀ {A B C : Elements.Point}, Elements.Triangle A B C → And (LT.lt (HAdd.hAdd (Elements.ang A B C) (Elements.ang B C A)) (HAdd.hAdd Elements.rightAngle Elements.rightAngle)) (And (LT.lt (HAdd.hAdd (Elements.ang B A C) (Elements.ang A C B)) (HAdd.hAdd Elements.rightAngle Elements.rightAngle)) (LT.lt (HAdd.hAdd (Elements.ang C A B) (Elements.ang A B C)) (HAdd.hAdd Elements.rightAngle Elements.rightAngle)))"),
  ("I.18", "Elements.BookI.Prop18", "proposition", "∀ {A B C : Elements.Point}, Elements.Triangle A B C → LT.lt (Elements.len A B) (Elements.len A C) → LT.lt (Elements.ang B C A) (Elements.ang A B C)"),
  ("I.19", "Elements.BookI.Prop19", "proposition", "∀ {A B C : Elements.Point}, Elements.Triangle A B C → LT.lt (Elements.ang B C A) (Elements.ang A B C) → LT.lt (Elements.len A B) (Elements.len A C)"),
  ("I.20", "Elements.BookI.Prop20", "proposition", "∀ {A B C : Elements.Point}, Elements.Triangle A B C → And (LT.lt (Elements.len B C) (HAdd.hAdd (Elements.len B A) (Elements.len A C))) (And (LT.lt (Elements.len A C) (HAdd.hAdd (Elements.len A B) (Elements.len B C))) (LT.lt (Elements.len A B) (HAdd.hAdd (Elements.len B C) (Elements.len C A))))"),
  ("I.21", "Elements.BookI.Prop21", "proposition", "∀ {A B C D : Elements.Point}, Elements.Triangle A B C → Elements.InsideTriangle D A B C → And (LT.lt (HAdd.hAdd (Elements.len B D) (Elements.len D C)) (HAdd.hAdd (Elements.len B A) (Elements.len A C))) (LT.lt (Elements.ang B A C) (Elements.ang B D C))"),
  ("I.22", "Elements.BookI.Prop22", "proposition", "∀ {A₁ A₂ B₁ B₂ C₁ C₂ E F P : Elements.Point}, LT.lt (Elements.len C₁ C₂) (HAdd.hAdd (Elements.len A₁ A₂) (Elements.len B₁ B₂)) → LT.lt (Elements.len B₁ B₂) (HAdd.hAdd (Elements.len A₁ A₂) (Elements.len C₁ C₂)) → LT.lt (Elements.len A₁ A₂) (HAdd.hAdd (Elements.len B₁ B₂) (Elements.len C₁ C₂)) → Ne F E → Not (Elements.Collinear F E P) → Exists fun (G : Elements.Point) => Exists fun (K : Elements.Point) => And (Elements.OnRay G F E) (And (Elements.SameSideOf K P F E) (And (Eq (Elements.len K F) (Elements.len A₁ A₂)) (And (Eq (Elements.len F G) (Elements.len B₁ B₂)) (Eq (Elements.len G K) (Elements.len C₁ C₂)))))"),
  ("I.23", "Elements.BookI.Prop23", "proposition", "∀ {A B C D E P : Elements.Point}, Ne A B → Elements.Triangle D C E → Not (Elements.Collinear A B P) → Exists fun (F : Elements.Point) => Exists fun (G : Elements.Point) => And (Elements.OnRay G A B) (And (Elements.SameSideOf F P A B) (Eq (Elements.ang F A G) (Elements.ang D C E)))"),
  ("I.24", "Elements.BookI.Prop24", "proposition", "∀ {A B C D E F : Elements.Point}, Elements.Triangle A B C → Elements.Triangle D E F → Eq (Elements.len A B) (Elements.len D E) → Eq (Elements.len A C) (Elements.len D F) → LT.lt (Elements.ang E D F) (Elements.ang B A C) → LT.lt (Elements.len E F) (Elements.len B C)"),
  ("I.25", "Elements.BookI.Prop25", "proposition", "∀ {A B C D E F : Elements.Point}, Elements.Triangle A B C → Elements.Triangle D E F → Eq (Elements.len A B) (Elements.len D E) → Eq (Elements.len A C) (Elements.len D F) → LT.lt (Elements.len E F) (Elements.len B C) → LT.lt (Elements.ang E D F) (Elements.ang B A C)"),
  ("I.26", "Elements.BookI.Prop26", "proposition", "∀ {A B C D E F : Elements.Point}, Elements.Triangle A B C → Elements.Triangle D E F → Eq (Elements.ang A B C) (Elements.ang D E F) → Eq (Elements.ang B C A) (Elements.ang E F D) → Or (Eq (Elements.len B C) (Elements.len E F)) (Eq (Elements.len A B) (Elements.len D E)) → And (Eq (Elements.len A B) (Elements.len D E)) (And (Eq (Elements.len A C) (Elements.len D F)) (And (Eq (Elements.len B C) (Elements.len E F)) (Eq (Elements.ang B A C) (Elements.ang E D F))))"),
  ("I.27", "Elements.BookI.Prop27", "proposition", "∀ {A B C D E F : Elements.Point}, Elements.Between A E B → Elements.Between C F D → Elements.OppositeSidesOf A D E F → Eq (Elements.ang A E F) (Elements.ang E F D) → Elements.AreParallel A B C D"),
  ("I.28", "Elements.BookI.Prop28", "proposition", "∀ {A B C D E F G H : Elements.Point}, Elements.Between A G B → Elements.Between C H D → Elements.Between E G H → Elements.Between G H F → Elements.SameSideOf B D E F → Or (Eq (Elements.ang E G B) (Elements.ang G H D)) (Eq (HAdd.hAdd (Elements.ang B G H) (Elements.ang G H D)) (HAdd.hAdd Elements.rightAngle Elements.rightAngle)) → Elements.AreParallel A B C D"),
  ("I.29", "Elements.BookI.Prop29", "proposition", "∀ {A B C D E F G H : Elements.Point}, Elements.AreParallel A B C D → Elements.Between A G B → Elements.Between C H D → Elements.Between E G H → Elements.Between G H F → Elements.SameSideOf B D E F → And (Eq (Elements.ang A G H) (Elements.ang G H D)) (And (Eq (Elements.ang E G B) (Elements.ang G H D)) (Eq (HAdd.hAdd (Elements.ang B G H) (Elements.ang G H D)) (HAdd.hAdd Elements.rightAngle Elements.rightAngle)))"),
  ("I.30", "Elements.BookI.Prop30", "proposition", "∀ {A B C D E F : Elements.Point}, Elements.AreParallel A B E F → Elements.AreParallel C D E F → Not (Elements.Collinear A B C) → Elements.AreParallel A B C D"),
  ("I.31", "Elements.BookI.Prop31", "proposition", "∀ {A B C : Elements.Point}, Ne B C → Not (Elements.Collinear B C A) → Exists fun (E : Elements.Point) => Exists fun (F : Elements.Point) => And (Elements.Between E A F) (Elements.AreParallel E F B C)"),
  ("I.32", "Elements.BookI.Prop32", "proposition", "∀ {A B C : Elements.Point}, Elements.Triangle A B C → And (∀ {D : Elements.Point}, Elements.Between B C D → Eq (Elements.ang A C D) (HAdd.hAdd (Elements.ang C A B) (Elements.ang A B C))) (Eq (HAdd.hAdd (HAdd.hAdd (Elements.ang A B C) (Elements.ang B C A)) (Elements.ang C A B)) (HAdd.hAdd Elements.rightAngle Elements.rightAngle))"),
  ("I.33", "Elements.BookI.Prop33", "proposition", "∀ {A B C D : Elements.Point}, Elements.AreParallel A B C D → Eq (Elements.len A B) (Elements.len C D) → Elements.SameSideOf B D A C → And (Eq (Elements.len A C) (Elements.len B D)) (Elements.AreParallel A C B D)"),
  ("I.34", "Elements.BookI.Prop34", "proposition", "∀ {A B C D : Elements.Point}, Elements.Parallelogram A C D B → And (Eq (Elements.len A B) (Elements.len C D)) (And (Eq (Elements.len A C) (Elements.len B D)) (And (Eq (Elements.ang B A C) (Elements.ang C D B)) (And (Eq (Elements.ang A B D) (Elements.ang A C D)) (Eq (Elements.area A B C) (Elements.area D C B)))))"),
  ("I.35", "Elements.BookI.Prop35", "proposition", "∀ {A B C D E F : Elements.Point}, Elements.Parallelogram A B C D → Elements.Parallelogram E B C F → (Exists fun (L : Elements.Line) => And (Elements.OnLine A L) (And (Elements.OnLine D L) (And (Elements.OnLine E L) (Elements.OnLine F L)))) → Eq (Elements.quadArea A B C D) (Elements.quadArea E B C F)"),
  ("I.36", "Elements.BookI.Prop36", "proposition", "∀ {A B C D E F G H : Elements.Point}, Elements.Parallelogram A B C D → Elements.Parallelogram E F G H → Eq (Elements.len B C) (Elements.len F G) → (Exists fun (L : Elements.Line) => And (Elements.OnLine A L) (And (Elements.OnLine D L) (And (Elements.OnLine E L) (Elements.OnLine H L)))) → (Exists fun (L : Elements.Line) => And (Elements.OnLine B L) (And (Elements.OnLine C L) (And (Elements.OnLine F L) (Elements.OnLine G L)))) → Eq (Elements.quadArea A B C D) (Elements.quadArea E F G H)"),
  ("I.37", "Elements.BookI.Prop37", "proposition", "∀ {A B C D : Elements.Point}, Elements.Triangle A B C → Elements.Triangle D B C → (Exists fun (L : Elements.Line) => Exists fun (M : Elements.Line) => And (Elements.Parallel L M) (And (Elements.OnLine A L) (And (Elements.OnLine D L) (And (Elements.OnLine B M) (Elements.OnLine C M))))) → Eq (Elements.area A B C) (Elements.area D B C)"),
  ("I.38", "Elements.BookI.Prop38", "proposition", "∀ {A B C D E F : Elements.Point}, Elements.Triangle A B C → Elements.Triangle D E F → Eq (Elements.len B C) (Elements.len E F) → (Exists fun (L : Elements.Line) => Exists fun (M : Elements.Line) => And (Elements.Parallel L M) (And (Elements.OnLine A L) (And (Elements.OnLine D L) (And (Elements.OnLine B M) (And (Elements.OnLine C M) (And (Elements.OnLine E M) (Elements.OnLine F M))))))) → Eq (Elements.area A B C) (Elements.area D E F)"),
  ("I.39", "Elements.BookI.Prop39", "proposition", "∀ {A B C D : Elements.Point} {L : Elements.Line}, Elements.Triangle A B C → Elements.Triangle D B C → Elements.OnLine B L → Elements.OnLine C L → Eq (Elements.area A B C) (Elements.area D B C) → Elements.SameSide A D L → Exists fun (M : Elements.Line) => And (Elements.Parallel M L) (And (Elements.OnLine A M) (Elements.OnLine D M))"),
  ("I.40", "Elements.BookI.Prop40", "proposition", "∀ {A B C D E F : Elements.Point} {L : Elements.Line}, Elements.Triangle A B C → Elements.Triangle D E F → Elements.OnLine B L → Elements.OnLine C L → Elements.OnLine E L → Elements.OnLine F L → Eq (Elements.len B C) (Elements.len E F) → Eq (Elements.area A B C) (Elements.area D E F) → Elements.SameSide A D L → Exists fun (M : Elements.Line) => And (Elements.Parallel M L) (And (Elements.OnLine A M) (Elements.OnLine D M))"),
  ("I.41", "Elements.BookI.Prop41", "proposition", "∀ {A B C D E : Elements.Point}, Elements.Parallelogram A B C D → Elements.Collinear A D E → Eq (Elements.quadArea A B C D) (HAdd.hAdd (Elements.area B E C) (Elements.area B E C))"),
  ("I.42", "Elements.BookI.Prop42", "proposition", "∀ {A B C D₁ D D₂ : Elements.Point}, Elements.Triangle A B C → Elements.Triangle D₁ D D₂ → Exists fun (E : Elements.Point) => Exists fun (F : Elements.Point) => Exists fun (G : Elements.Point) => And (Elements.Between B E C) (And (Elements.SameSideOf F A B C) (And (Elements.Parallelogram F E C G) (And (Eq (Elements.ang C E F) (Elements.ang D₁ D D₂)) (Eq (Elements.quadArea F E C G) (Elements.area A B C)))))"),
  ("I.43", "Elements.BookI.Prop43", "proposition", "And (∀ {A B C D E F G H K : Elements.Point}, Elements.Parallelogram A B C D → Elements.Between A K C → Elements.Between A E B → Elements.Between B G C → Elements.Between C F D → Elements.Between D H A → Elements.Parallelogram A E K H → Elements.Parallelogram K G C F → Eq (Elements.quadArea E B G K) (Elements.quadArea H K F D)) (And (∀ {A B C D E F G H K L : Elements.Point}, Elements.Parallelogram A B C D → Elements.Between A K L → Elements.Between K L C → Elements.Between A E B → Elements.Between B G C → Elements.Between C F D → Elements.Between D H A → Elements.Parallelogram A E K H → Elements.Parallelogram L G C F → Eq (HAdd.hAdd (Elements.quadArea E B G L) (Elements.area E L K)) (HAdd.hAdd (Elements.quadArea H K L F) (Elements.area H F D))) (∀ {A B C D E F G H K L M N : Elements.Point}, Elements.Parallelogram A B C D → Elements.Between A M N → Elements.Between M N C → Elements.Between A E B → Elements.Between B H C → Elements.Between C G D → Elements.Between D F A → Elements.Parallelogram A E N F → Elements.Parallelogram M H C G → Elements.Between E K N → Elements.Between M K H → Elements.Between M L G → Elements.Between F L N → Eq (HAdd.hAdd (Elements.quadArea F D G L) (Elements.area K M N)) (HAdd.hAdd (Elements.quadArea E B H K) (Elements.area L M N))))"),
  ("I.44", "Elements.BookI.Prop44", "proposition", "∀ {A B C₁ C₂ C₃ D₁ D D₂ P : Elements.Point}, Ne A B → Elements.Triangle C₁ C₂ C₃ → Elements.Triangle D₁ D D₂ → Not (Elements.Collinear A B P) → Exists fun (L : Elements.Point) => Exists fun (M : Elements.Point) => And (Elements.SameSideOf M P A B) (And (Elements.Parallelogram A B M L) (And (Eq (Elements.ang A B M) (Elements.ang D₁ D D₂)) (Eq (Elements.quadArea A B M L) (Elements.area C₁ C₂ C₃))))"),
  ("I.45", "Elements.BookI.Prop45", "proposition", "∀ {E₁ E E₂ : Elements.Point} (F : Elements.Figures.Outline), Elements.Triangle E₁ E E₂ → Exists fun (K : Elements.Point) => Exists fun (P : Elements.Point) => Exists fun (L : Elements.Point) => Exists fun (M : Elements.Point) => And (Elements.Parallelogram K P L M) (And (Eq (Elements.ang P K M) (Elements.ang E₁ E E₂)) (Eq (Elements.quadArea K P L M) (Elements.Figures.Outline.area F)))"),
  ("I.46", "Elements.BookI.Prop46", "proposition", "∀ {A B P : Elements.Point}, Ne A B → Not (Elements.Collinear A B P) → Exists fun (D : Elements.Point) => Exists fun (E : Elements.Point) => And (Elements.Square A D E B) (And (Elements.SameSideOf D P A B) (Elements.SameSideOf E P A B))"),
  ("I.47", "Elements.BookI.Prop47", "proposition", "∀ {A B C D E F G H K : Elements.Point}, Elements.Triangle A B C → Eq (Elements.ang B A C) Elements.rightAngle → Elements.Square B D E C → Elements.Square A B F G → Elements.Square A C K H → Eq (Elements.quadArea B D E C) (HAdd.hAdd (Elements.quadArea A B F G) (Elements.quadArea A C K H))"),
  ("I.48", "Elements.BookI.Prop48", "proposition", "∀ {A B C P Q R S T U : Elements.Point}, Elements.Triangle A B C → Elements.Square B P Q C → Elements.Square A B R S → Elements.Square A C T U → Eq (Elements.quadArea B P Q C) (HAdd.hAdd (Elements.quadArea A B R S) (Elements.quadArea A C T U)) → Eq (Elements.ang B A C) Elements.rightAngle"),
  ("I.15 Por.", "Elements.BookI.Prop15.porism", "porism", "∀ {A B C D E : Elements.Point}, Elements.Between A E B → Elements.Between C E D → Not (Elements.Collinear A B C) → Eq (HAdd.hAdd (HAdd.hAdd (Elements.ang A E C) (Elements.ang C E B)) (HAdd.hAdd (Elements.ang B E D) (Elements.ang D E A))) (HAdd.hAdd (HAdd.hAdd Elements.rightAngle Elements.rightAngle) (HAdd.hAdd Elements.rightAngle Elements.rightAngle))"),
  ("I.30 unique", "Elements.BookI.Prop30.unique", "companion", "∀ {L M N : Elements.Line} {G H : Elements.Point}, Elements.Parallel L N → Elements.Parallel M N → Elements.OnLine G L → Elements.OnLine G M → Elements.OnLine H N → Eq L M"),
  ("I.39 special", "Elements.BookI.Prop39.special", "companion", "∀ {A B C D : Elements.Point}, Elements.Triangle A B C → Elements.Triangle D B C → Eq (Elements.area A B C) (Elements.area D B C) → Elements.SameSideOf A D B C → Ne A D → Elements.AreParallel A D B C"),
  ("I.40 join", "Elements.BookI.Prop40.join", "companion", "∀ {A B C D E F : Elements.Point} {L : Elements.Line}, Elements.Triangle A B C → Elements.Triangle D E F → Elements.OnLine B L → Elements.OnLine C L → Elements.OnLine E L → Elements.OnLine F L → Eq (Elements.len B C) (Elements.len E F) → Eq (Elements.area A B C) (Elements.area D E F) → Elements.SameSide A D L → Ne A D → Elements.AreParallel A D B C"),
  ("I.40 special", "Elements.BookI.Prop40.special", "companion", "∀ {A B C D E : Elements.Point}, Elements.Triangle A B C → Elements.Triangle C D E → Elements.Between B C E → Eq (Elements.len B C) (Elements.len C E) → Eq (Elements.area A B C) (Elements.area C D E) → Elements.SameSideOf A D B E → Ne A D → Elements.AreParallel A D B E"),
  ("I.43 apart", "Elements.BookI.Prop43.apart", "companion", "∀ {A B C D E F G H K L : Elements.Point}, Elements.Parallelogram A B C D → Elements.Between A K L → Elements.Between K L C → Elements.Between A E B → Elements.Between B G C → Elements.Between C F D → Elements.Between D H A → Elements.Parallelogram A E K H → Elements.Parallelogram L G C F → Eq (HAdd.hAdd (Elements.quadArea E B G L) (Elements.area E L K)) (HAdd.hAdd (Elements.quadArea H K L F) (Elements.area H F D))"),
  ("I.43 overlap", "Elements.BookI.Prop43.overlap", "companion", "∀ {A B C D E F G H K L M N : Elements.Point}, Elements.Parallelogram A B C D → Elements.Between A M N → Elements.Between M N C → Elements.Between A E B → Elements.Between B H C → Elements.Between C G D → Elements.Between D F A → Elements.Parallelogram A E N F → Elements.Parallelogram M H C G → Elements.Between E K N → Elements.Between M K H → Elements.Between M L G → Elements.Between F L N → Eq (HAdd.hAdd (Elements.quadArea F D G L) (Elements.area K M N)) (HAdd.hAdd (Elements.quadArea E B H K) (Elements.area L M N))"),
  ("I.43 special", "Elements.BookI.Prop43.special", "companion", "∀ {A B C D E F G H K : Elements.Point}, Elements.Parallelogram A B C D → Elements.Between A K C → Elements.Between A E B → Elements.Between B G C → Elements.Between C F D → Elements.Between D H A → Elements.Parallelogram A E K H → Elements.Parallelogram K G C F → Eq (Elements.quadArea E B G K) (Elements.quadArea H K F D)"),
  ("I.45 apart", "Elements.BookI.Prop45.apart", "companion", "∀ {E₁ E E₂ : Elements.Point} (R : Elements.Apart), Elements.Triangle E₁ E E₂ → Exists fun (K : Elements.Point) => Exists fun (F : Elements.Point) => Exists fun (L : Elements.Point) => Exists fun (M : Elements.Point) => And (Elements.Parallelogram K F L M) (And (Eq (Elements.ang F K M) (Elements.ang E₁ E E₂)) (Eq (Elements.quadArea K F L M) (Elements.Apart.area R)))"),
  ("I.45 append", "Elements.BookI.Prop45.append", "companion", "∀ {A B C K F L M E₁ E E₂ : Elements.Point}, Elements.Parallelogram K F L M → Eq (Elements.ang F K M) (Elements.ang E₁ E E₂) → Elements.Triangle A B C → Elements.Triangle E₁ E E₂ → Exists fun (K' : Elements.Point) => Exists fun (F' : Elements.Point) => Exists fun (L' : Elements.Point) => Exists fun (M' : Elements.Point) => And (Elements.Parallelogram K' F' L' M') (And (Eq (Elements.ang F' K' M') (Elements.ang E₁ E E₂)) (Eq (Elements.quadArea K' F' L' M') (HAdd.hAdd (Elements.quadArea K F L M) (Elements.area A B C))))"),
  ("I.45 fan", "Elements.BookI.Prop45.fan", "companion", "∀ {A₀ A₁ A₂ E₁ E E₂ : Elements.Point} {ps : List Elements.Point}, (∀ (s : Prod Elements.Point Elements.Point), Membership.mem (Elements.segments (List.cons A₁ (List.cons A₂ ps))) s → Elements.Triangle A₀ (Prod.fst s) (Prod.snd s)) → (∀ (t : Prod Elements.Point (Prod Elements.Point Elements.Point)), Membership.mem (Elements.triples (List.cons A₁ (List.cons A₂ ps))) t → Elements.OppositeSidesOf (Prod.fst t) (Prod.snd (Prod.snd t)) A₀ (Prod.fst (Prod.snd t))) → LT.lt (Elements.Magnitude.sum (List.map (fun (s : Prod Elements.Point Elements.Point) => Elements.ang (Prod.fst s) A₀ (Prod.snd s)) (Elements.segments (List.cons A₁ (List.cons A₂ ps))))) (HAdd.hAdd (HAdd.hAdd Elements.rightAngle Elements.rightAngle) (HAdd.hAdd Elements.rightAngle Elements.rightAngle)) → Elements.Triangle E₁ E E₂ → Exists fun (R : Elements.Rectilineal) => And (Eq (Elements.Rectilineal.pieces R) (List.map (fun (s : Prod Elements.Point Elements.Point) => Prod.mk A₀ (Prod.mk (Prod.fst s) (Prod.snd s))) (Elements.segments (List.cons A₁ (List.cons A₂ ps))))) (Exists fun (K : Elements.Point) => Exists fun (F : Elements.Point) => Exists fun (L : Elements.Point) => Exists fun (M : Elements.Point) => And (Elements.Parallelogram K F L M) (And (Eq (Elements.ang F K M) (Elements.ang E₁ E E₂)) (Eq (Elements.quadArea K F L M) (Elements.Rectilineal.area R))))"),
  ("I.45 fan_boundary", "Elements.BookI.Prop45.fan_boundary", "companion", "∀ {O A B : Elements.Point} {ps : List Elements.Point}, (∀ (s : Prod Elements.Point Elements.Point), Membership.mem (Elements.segments (List.cons A (List.cons B ps))) s → Elements.Triangle O (Prod.fst s) (Prod.snd s)) → (∀ (t : Prod Elements.Point (Prod Elements.Point Elements.Point)), Membership.mem (Elements.triples (List.cons A (List.cons B ps))) t → Elements.OppositeSidesOf (Prod.fst t) (Prod.snd (Prod.snd t)) O (Prod.fst (Prod.snd t))) → LT.lt (Elements.Magnitude.sum (List.map (fun (s : Prod Elements.Point Elements.Point) => Elements.ang (Prod.fst s) O (Prod.snd s)) (Elements.segments (List.cons A (List.cons B ps))))) (HAdd.hAdd (HAdd.hAdd Elements.rightAngle Elements.rightAngle) (HAdd.hAdd Elements.rightAngle Elements.rightAngle)) → Exists fun (F : Elements.Figures.Outline) => And (Eq (Elements.Figures.Outline.loops F) (List.cons (List.cons O (List.cons A (List.cons B ps))) List.nil)) (Exists fun (R : Elements.Apart) => And (Eq (Elements.Apart.pieces R) (List.map (fun (s : Prod Elements.Point Elements.Point) => Prod.mk O (Prod.mk (Prod.fst s) (Prod.snd s))) (Elements.segments (List.cons A (List.cons B ps))))) (Elements.Figures.Divides (Elements.Figures.Outline.Region F) R))"),
  ("I.45 figure", "Elements.BookI.Prop45.figure", "companion", "∀ {E₁ E E₂ : Elements.Point} (R : Elements.Rectilineal), Elements.Triangle E₁ E E₂ → Exists fun (K : Elements.Point) => Exists fun (F : Elements.Point) => Exists fun (L : Elements.Point) => Exists fun (M : Elements.Point) => And (Elements.Parallelogram K F L M) (And (Eq (Elements.ang F K M) (Elements.ang E₁ E E₂)) (Eq (Elements.quadArea K F L M) (Elements.Rectilineal.area R)))"),
  ("I.45 pair", "Elements.BookI.Prop45.pair", "companion", "∀ {A B C D E₁ E E₂ : Elements.Point}, Elements.Triangle A B D → Elements.Triangle D B C → Elements.Triangle E₁ E E₂ → Exists fun (K : Elements.Point) => Exists fun (F : Elements.Point) => Exists fun (L : Elements.Point) => Exists fun (M : Elements.Point) => And (Elements.Parallelogram K F L M) (And (Eq (Elements.ang F K M) (Elements.ang E₁ E E₂)) (Eq (Elements.quadArea K F L M) (HAdd.hAdd (Elements.area A B D) (Elements.area D B C))))"),
  ("I.45 sum", "Elements.BookI.Prop45.sum", "companion", "∀ {E₁ E E₂ : Elements.Point} (ts : List (Prod Elements.Point (Prod Elements.Point Elements.Point))), Ne ts List.nil → (∀ (t : Prod Elements.Point (Prod Elements.Point Elements.Point)), Membership.mem ts t → Elements.Triangle (Prod.fst t) (Prod.fst (Prod.snd t)) (Prod.snd (Prod.snd t))) → Elements.Triangle E₁ E E₂ → Exists fun (K : Elements.Point) => Exists fun (F : Elements.Point) => Exists fun (L : Elements.Point) => Exists fun (M : Elements.Point) => And (Elements.Parallelogram K F L M) (And (Eq (Elements.ang F K M) (Elements.ang E₁ E E₂)) (Eq (Elements.quadArea K F L M) (Elements.Magnitude.sum (List.map (fun (t : Prod Elements.Point (Prod Elements.Point Elements.Point)) => Elements.area (Prod.fst t) (Prod.fst (Prod.snd t)) (Prod.snd (Prod.snd t))) ts))))"),
  ("I.47 sq", "Elements.BookI.Prop47.sq", "companion", "∀ {A B C : Elements.Point}, Elements.Triangle A B C → Eq (Elements.ang B A C) Elements.rightAngle → Eq (Elements.sq B C) (HAdd.hAdd (Elements.sq B A) (Elements.sq A C))"),
  ("I.48 sq", "Elements.BookI.Prop48.sq", "companion", "∀ {A B C : Elements.Point}, Elements.Triangle A B C → Eq (Elements.sq B C) (HAdd.hAdd (Elements.sq B A) (Elements.sq A C)) → Eq (Elements.ang B A C) Elements.rightAngle")]

/-- The vocabulary at the frozen tree (facts.json `vocabulary`), 150 words. -/
def frozenWords : List (String × String) := [
  ("Angle", "def : Type := Elements.Magnitude Elements.Kind.angle"),
  ("Apart", "structure : Type"),
  ("Apart.area", "def : Elements.Apart → Elements.Area := fun (R : Elements.Apart) => Elements.Magnitude.sum (List.map (fun (t : Prod Elements.Point (Prod Elements.Point Elements.Point)) => Elements.area (Prod.fst t) (Prod.fst (Prod.snd t)) (Prod.snd (Prod.snd t))) (Elements.Apart.pieces R))"),
  ("Apart.mk", "constructor : (pieces : List (Prod Elements.Point (Prod Elements.Point Elements.Point))) → Ne pieces List.nil → (∀ (t : Prod Elements.Point (Prod Elements.Point Elements.Point)), Membership.mem pieces t → Elements.Triangle (Prod.fst t) (Prod.fst (Prod.snd t)) (Prod.snd (Prod.snd t))) → List.Pairwise (fun (s s' : Prod Elements.Point (Prod Elements.Point Elements.Point)) => ∀ (Y : Elements.Point), Elements.InsideTriangle Y (Prod.fst s) (Prod.fst (Prod.snd s)) (Prod.snd (Prod.snd s)) → Not (Elements.InsideTriangle Y (Prod.fst s') (Prod.fst (Prod.snd s')) (Prod.snd (Prod.snd s')))) pieces → Elements.Apart"),
  ("Apart.pieces", "def : Elements.Apart → List (Prod Elements.Point (Prod Elements.Point Elements.Point)) := fun (self : Elements.Apart) => self.1"),
  ("Arc", "structure : Type"),
  ("Arc.B", "def : Elements.Arc → Elements.Point := fun (self : Elements.Arc) => self.2"),
  ("Arc.C", "def : Elements.Arc → Elements.Point := fun (self : Elements.Arc) => self.3"),
  ("Arc.Congruent", "def : Elements.Arc → Elements.Arc → Prop := fun (a b : Elements.Arc) => Exists fun (f : Elements.Point → Elements.Point) => And (Eq (f (Elements.Arc.B a)) (Elements.Arc.B b)) (And (Eq (f (Elements.Arc.C a)) (Elements.Arc.C b)) (And (Elements.Places f (fun (x : Elements.Point) => Elements.InSegment x a) fun (x : Elements.Point) => Elements.InSegment x b) (Elements.Places f (fun (x : Elements.Point) => Elements.OnArc x a) fun (x : Elements.Point) => Elements.OnArc x b)))"),
  ("Arc.Drawn", "def : Elements.Arc → Prop := fun (a : Elements.Arc) => And (Elements.OnCircle (Elements.Arc.B a) (Elements.Arc.circle a)) (And (Elements.OnCircle (Elements.Arc.C a) (Elements.Arc.circle a)) (Not (Elements.Collinear (Elements.Arc.B a) (Elements.Arc.C a) (Elements.Arc.K a))))"),
  ("Arc.Greater", "def : Elements.Arc → Prop := fun (a : Elements.Arc) => Exists fun (O : Elements.Point) => And (Elements.Centre O (Elements.Arc.circle a)) (Elements.SameSideOf O (Elements.Arc.K a) (Elements.Arc.B a) (Elements.Arc.C a))"),
  ("Arc.K", "def : Elements.Arc → Elements.Point := fun (self : Elements.Arc) => self.4"),
  ("Arc.Less", "def : Elements.Arc → Prop := fun (a : Elements.Arc) => Exists fun (O : Elements.Point) => And (Elements.Centre O (Elements.Arc.circle a)) (Elements.OppositeSidesOf O (Elements.Arc.K a) (Elements.Arc.B a) (Elements.Arc.C a))"),
  ("Arc.Semicircle", "def : Elements.Arc → Prop := fun (a : Elements.Arc) => Exists fun (O : Elements.Point) => And (Elements.Centre O (Elements.Arc.circle a)) (Elements.Collinear (Elements.Arc.B a) (Elements.Arc.C a) O)"),
  ("Arc.circle", "def : Elements.Arc → Elements.Circle := fun (self : Elements.Arc) => self.1"),
  ("Arc.measure", "def : Elements.Arc → Elements.Angle := fun (a : Elements.Arc) => Elements.circumference (Elements.Arc.circle a) (Elements.Arc.B a) (Elements.Arc.K a) (Elements.Arc.C a)"),
  ("Arc.mk", "constructor : Elements.Circle → Elements.Point → Elements.Point → Elements.Point → Elements.Arc"),
  ("AreParallel", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C D : Elements.Point) => And (Ne A B) (And (Ne C D) (∀ (L M : Elements.Line), Elements.OnLine A L → Elements.OnLine B L → Elements.OnLine C M → Elements.OnLine D M → Elements.Parallel L M))"),
  ("Area", "def : Type := Elements.Magnitude Elements.Kind.area"),
  ("Between", "opaque : Elements.Point → Elements.Point → Elements.Point → Prop"),
  ("Centre", "opaque : Elements.Point → Elements.Circle → Prop"),
  ("Circle", "opaque : Type"),
  ("CirclesCutAt", "def : Elements.Circle → Elements.Circle → Elements.Point → Prop := fun (α β : Elements.Circle) (C : Elements.Point) => And (Elements.OnCircle C α) (And (Elements.OnCircle C β) (And (Not (Elements.SameCircle α β)) (And (Elements.CrossesAt α β C) (Elements.CrossesAt β α C))))"),
  ("CirclesMeet", "def : Elements.Circle → Elements.Circle → Prop := fun (α β : Elements.Circle) => Exists fun (A : Elements.Point) => Exists fun (B : Elements.Point) => And (Ne A B) (And (Elements.OnCircle A α) (And (Elements.OnCircle A β) (And (Elements.OnCircle B α) (Elements.OnCircle B β))))"),
  ("CirclesTouchAt", "def : Elements.Circle → Elements.Circle → Elements.Point → Prop := fun (α β : Elements.Circle) (C : Elements.Point) => And (Elements.OnCircle C α) (And (Elements.OnCircle C β) (And (Not (Elements.SameCircle α β)) (Not (Elements.CirclesCutAt α β C))))"),
  ("Collinear", "def : Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C : Elements.Point) => Exists fun (L : Elements.Line) => And (Elements.OnLine A L) (And (Elements.OnLine B L) (Elements.OnLine C L))"),
  ("Contain", "def : Elements.Length → Elements.Length → Elements.Area → Prop := fun (a b : Elements.Length) (x : Elements.Area) => Or (And (Or (Eq a 0) (Eq b 0)) (Eq x 0)) (Exists fun (P : Elements.Point) => Exists fun (Q : Elements.Point) => Exists fun (R : Elements.Point) => Exists fun (S : Elements.Point) => And (Elements.Rectangle P Q R S) (And (Eq (Elements.len P Q) a) (And (Eq (Elements.len P S) b) (Eq (Elements.quadArea P Q R S) x))))"),
  ("Corners", "def : Prod Elements.Point (Prod Elements.Point Elements.Point) → Elements.Point → Elements.Point → Elements.Point → Prop := fun (t : Prod Elements.Point (Prod Elements.Point Elements.Point)) (P Q R : Elements.Point) => Or (Eq t (Prod.mk P (Prod.mk Q R))) (Or (Eq t (Prod.mk Q (Prod.mk R P))) (Or (Eq t (Prod.mk R (Prod.mk P Q))) (Or (Eq t (Prod.mk Q (Prod.mk P R))) (Or (Eq t (Prod.mk P (Prod.mk R Q))) (Eq t (Prod.mk R (Prod.mk Q P)))))))"),
  ("CrossesAt", "def : Elements.Circle → Elements.Circle → Elements.Point → Prop := fun (α β : Elements.Circle) (C : Elements.Point) => ∀ (γ : Elements.Circle), Elements.Centre C γ → And (Exists fun (P : Elements.Point) => And (Elements.InsideCircle P γ) (And (Elements.OnCircle P α) (Elements.InsideCircle P β))) (Exists fun (Q : Elements.Point) => And (Elements.InsideCircle Q γ) (And (Elements.OnCircle Q α) (Elements.OutsideCircle Q β)))"),
  ("EqualCircles", "def : Elements.Circle → Elements.Circle → Prop := fun (α β : Elements.Circle) => Exists fun (G : Elements.Point) => Exists fun (H : Elements.Point) => Exists fun (P : Elements.Point) => Exists fun (Q : Elements.Point) => And (Elements.Centre G α) (And (Elements.Centre H β) (And (Elements.OnCircle P α) (And (Elements.OnCircle Q β) (Eq (Elements.len G P) (Elements.len H Q)))))"),
  ("Equilateral", "def : Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C : Elements.Point) => And (Elements.Triangle A B C) (And (Eq (Elements.len A B) (Elements.len B C)) (Eq (Elements.len B C) (Elements.len C A)))"),
  ("Figures.CompatibleLoops", "def : List Elements.Point → List Elements.Point → Prop := fun (ps qs : List Elements.Point) => And (∀ (X : Elements.Point), Elements.Figures.LoopBoundary ps X → Elements.Figures.LoopBoundary qs X → Or (Membership.mem ps X) (Membership.mem qs X)) (Or (∀ (X : Elements.Point), Elements.Figures.LoopInside ps X → Not (Elements.Figures.LoopInside qs X)) (Or (∀ (X : Elements.Point), Elements.Figures.LoopRegion ps X → Elements.Figures.LoopRegion qs X) (∀ (X : Elements.Point), Elements.Figures.LoopRegion qs X → Elements.Figures.LoopRegion ps X)))"),
  ("Figures.Covers", "def : List (Prod Elements.Point (Prod Elements.Point Elements.Point)) → Elements.Point → Prop := fun (ts : List (Prod Elements.Point (Prod Elements.Point Elements.Point))) (X : Elements.Point) => Exists fun (t : Prod Elements.Point (Prod Elements.Point Elements.Point)) => And (Membership.mem ts t) (Elements.OnOrInsideTriangle X (Prod.fst t) (Prod.fst (Prod.snd t)) (Prod.snd (Prod.snd t)))"),
  ("Figures.Divides", "def : (Elements.Point → Prop) → Elements.Apart → Prop := fun (U : Elements.Point → Prop) (R : Elements.Apart) => ∀ (X : Elements.Point), Iff (Elements.Figures.Covers (Elements.Apart.pieces R) X) (U X)"),
  ("Figures.GoodRay", "def : List Elements.Point → Elements.Point → Elements.Point → Prop := fun (ps : List Elements.Point) (X Q : Elements.Point) => And (Ne X Q) (∀ (V : Elements.Point), Membership.mem ps V → Not (Elements.Collinear X Q V))"),
  ("Figures.LoopBoundary", "def : List Elements.Point → Elements.Point → Prop := fun (ps : List Elements.Point) (X : Elements.Point) => Exists fun (s : Prod Elements.Point Elements.Point) => And (Membership.mem (Elements.Figures.sides ps) s) (Elements.OnFiniteLine X (Prod.fst s) (Prod.snd s))"),
  ("Figures.LoopInside", "def : List Elements.Point → Elements.Point → Prop := fun (ps : List Elements.Point) (X : Elements.Point) => And (Not (Elements.Figures.LoopBoundary ps X)) (Exists fun (Q : Elements.Point) => And (Elements.Figures.GoodRay ps X Q) (Eq (HMod.hMod (Elements.Figures.crossingCount ps X Q) 2) 1))"),
  ("Figures.LoopRegion", "def : List Elements.Point → Elements.Point → Prop := fun (ps : List Elements.Point) (X : Elements.Point) => Or (Elements.Figures.LoopBoundary ps X) (Elements.Figures.LoopInside ps X)"),
  ("Figures.Outline", "structure : Type"),
  ("Figures.Outline.Boundary", "def : Elements.Figures.Outline → Elements.Point → Prop := fun (F : Elements.Figures.Outline) (X : Elements.Point) => Exists fun (ps : List Elements.Point) => And (Membership.mem (Elements.Figures.Outline.loops F) ps) (Elements.Figures.LoopBoundary ps X)"),
  ("Figures.Outline.Inside", "def : Elements.Figures.Outline → Elements.Point → Prop := fun (F : Elements.Figures.Outline) (X : Elements.Point) => And (Not (Elements.Figures.Outline.Boundary F X)) (Eq (HMod.hMod (Elements.Figures.Outline.depth F X) 2) 1)"),
  ("Figures.Outline.Region", "def : Elements.Figures.Outline → Elements.Point → Prop := fun (F : Elements.Figures.Outline) (X : Elements.Point) => Or (Elements.Figures.Outline.Boundary F X) (Elements.Figures.Outline.Inside F X)"),
  ("Figures.Outline.area", "def : Elements.Figures.Outline → Elements.Area := fun (F : Elements.Figures.Outline) => Classical.epsilon fun (a : Elements.Area) => Exists fun (R : Elements.Apart) => And (Elements.Figures.Divides (Elements.Figures.Outline.Region F) R) (Eq (Elements.Apart.area R) a)"),
  ("Figures.Outline.depth", "def : Elements.Figures.Outline → Elements.Point → Nat := fun (F : Elements.Figures.Outline) (X : Elements.Point) => List.length (List.filter (fun (ps : List Elements.Point) => Decidable.decide (Elements.Figures.LoopInside ps X)) (Elements.Figures.Outline.loops F))"),
  ("Figures.Outline.loops", "def : Elements.Figures.Outline → List (List Elements.Point) := fun (self : Elements.Figures.Outline) => self.1"),
  ("Figures.Outline.mk", "constructor : (loops : List (List Elements.Point)) → Ne loops List.nil → (∀ (ps : List Elements.Point), Membership.mem loops ps → Elements.Figures.SimpleLoop ps) → List.Pairwise Elements.Figures.CompatibleLoops loops → Elements.Figures.Outline"),
  ("Figures.RayCrosses", "def : Elements.Point → Elements.Point → Prod Elements.Point Elements.Point → Prop := fun (X Q : Elements.Point) (s : Prod Elements.Point Elements.Point) => Exists fun (Y : Elements.Point) => And (Elements.OnRay Y X Q) (Elements.Between (Prod.fst s) Y (Prod.snd s))"),
  ("Figures.SimpleLoop", "def : List Elements.Point → Prop := fun (ps : List Elements.Point) => And (LE.le 3 (List.length ps)) (And (List.Nodup ps) (And (∀ (s : Prod Elements.Point Elements.Point), Membership.mem (Elements.Figures.sides ps) s → Ne (Prod.fst s) (Prod.snd s)) (List.Pairwise (fun (s t : Prod Elements.Point Elements.Point) => ∀ (X : Elements.Point), Elements.OnFiniteLine X (Prod.fst s) (Prod.snd s) → Elements.OnFiniteLine X (Prod.fst t) (Prod.snd t) → And (Or (Eq X (Prod.fst s)) (Eq X (Prod.snd s))) (Or (Eq X (Prod.fst t)) (Eq X (Prod.snd t)))) (Elements.Figures.sides ps))))"),
  ("Figures.crossingCount", "def : List Elements.Point → Elements.Point → Elements.Point → Nat := fun (ps : List Elements.Point) (X Q : Elements.Point) => List.length (List.filter (fun (s : Prod Elements.Point Elements.Point) => Decidable.decide (Elements.Figures.RayCrosses X Q s)) (Elements.Figures.sides ps))"),
  ("Figures.sides", "def : List Elements.Point → List (Prod Elements.Point Elements.Point) := fun (x : List Elements.Point) => Elements.Figures.sides.match_1 (fun (x : List Elements.Point) => List (Prod Elements.Point Elements.Point)) x (fun (_ : Unit) => List.nil) fun (c : Elements.Point) (cs : List Elements.Point) => Elements.segments (HAppend.hAppend (List.cons c cs) (List.cons c List.nil))"),
  ("Figures.sides.match_1", "def : (motive : List Elements.Point → Sort u_1) → (x : List Elements.Point) → (Unit → motive List.nil) → ((c : Elements.Point) → (cs : List Elements.Point) → motive (List.cons c cs)) → motive x := fun (motive : List Elements.Point → Sort u_1) (x : List Elements.Point) (h_1 : Unit → motive List.nil) (h_2 : (c : Elements.Point) → (cs : List Elements.Point) → motive (List.cons c cs)) => List.casesOn x (h_1 Unit.unit) fun (head : Elements.Point) (tail : List Elements.Point) => h_2 head tail"),
  ("Fitted", "inductive : List (Prod Elements.Point (Prod Elements.Point Elements.Point)) → Prop"),
  ("Fitted.glue", "constructor : ∀ {ps : List (Prod Elements.Point (Prod Elements.Point Elements.Point))} {t : Prod Elements.Point (Prod Elements.Point Elements.Point)} {P Q R X : Elements.Point}, Elements.Fitted ps → Membership.mem ps t → Elements.Corners t P Q R → Elements.OppositeSidesOf X R P Q → (∀ (Y : Elements.Point), Elements.OnOrInsideTriangle Y P Q X → ∀ (s : Prod Elements.Point (Prod Elements.Point Elements.Point)), Membership.mem ps s → Elements.OnOrInsideTriangle Y (Prod.fst s) (Prod.fst (Prod.snd s)) (Prod.snd (Prod.snd s)) → Elements.OnFiniteLine Y P Q) → Elements.Fitted (HAppend.hAppend ps (List.cons (Prod.mk P (Prod.mk Q X)) List.nil))"),
  ("Fitted.single", "constructor : ∀ {A B C : Elements.Point}, Elements.Triangle A B C → Elements.Fitted (List.cons (Prod.mk A (Prod.mk B C)) List.nil)"),
  ("Foot", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (E A B F : Elements.Point) => And (Elements.Collinear A B F) (And (Elements.Collinear A B E → Eq F E) (Not (Elements.Collinear A B E) → ∀ (P : Elements.Point), Elements.Collinear A B P → Ne P F → Eq (Elements.ang E F P) Elements.rightAngle))"),
  ("InOrder", "def : List Elements.Point → Prop := fun (x : List Elements.Point) => List.brecOn x Elements.InOrder._f"),
  ("InOrder._f", "def : (x : List Elements.Point) → List.below x → Prop := fun (x : List Elements.Point) (f : List.below x) => Elements.InOrder.match_1 (fun (x : List Elements.Point) => List.below x → Prop) x (fun (_ : Unit) (x : List.below List.nil) => True) (fun (head : Elements.Point) (x : List.below (List.cons head List.nil)) => True) (fun (p q : Elements.Point) (x : List.below (List.cons p (List.cons q List.nil))) => Ne p q) (fun (p q r : Elements.Point) (rest : List Elements.Point) (x : List.below (List.cons p (List.cons q (List.cons r rest)))) => And (Ne p q) (And (Elements.Between p q r) x.1)) f"),
  ("InOrder.match_1", "def : (motive : List Elements.Point → Sort u_1) → (x : List Elements.Point) → (Unit → motive List.nil) → ((head : Elements.Point) → motive (List.cons head List.nil)) → ((p q : Elements.Point) → motive (List.cons p (List.cons q List.nil))) → ((p q r : Elements.Point) → (rest : List Elements.Point) → motive (List.cons p (List.cons q (List.cons r rest)))) → motive x := fun (motive : List Elements.Point → Sort u_1) (x : List Elements.Point) (h_1 : Unit → motive List.nil) (h_2 : (head : Elements.Point) → motive (List.cons head List.nil)) (h_3 : (p q : Elements.Point) → motive (List.cons p (List.cons q List.nil))) (h_4 : (p q r : Elements.Point) → (rest : List Elements.Point) → motive (List.cons p (List.cons q (List.cons r rest)))) => List.casesOn x (h_1 Unit.unit) fun (head : Elements.Point) (tail : List Elements.Point) => List.casesOn tail (h_2 head) fun (head_1 : Elements.Point) (tail : List Elements.Point) => List.casesOn tail (h_3 head head_1) fun (head_2 : Elements.Point) (tail : List Elements.Point) => h_4 head head_1 head_2 tail"),
  ("InSegment", "def : Elements.Point → Elements.Arc → Prop := fun (P : Elements.Point) (a : Elements.Arc) => And (Or (Elements.InsideCircle P (Elements.Arc.circle a)) (Elements.OnCircle P (Elements.Arc.circle a))) (Elements.OnSideOrLine P (Elements.Arc.K a) (Elements.Arc.B a) (Elements.Arc.C a))"),
  ("InsideCircle", "opaque : Elements.Point → Elements.Circle → Prop"),
  ("InsideTriangle", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (D A B C : Elements.Point) => And (Elements.SameSideOf D A B C) (And (Elements.SameSideOf D B C A) (Elements.SameSideOf D C A B))"),
  ("IsAcute", "def : Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C : Elements.Point) => LT.lt (Elements.ang A B C) Elements.rightAngle"),
  ("IsObtuse", "def : Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C : Elements.Point) => LT.lt Elements.rightAngle (Elements.ang A B C)"),
  ("IsRightAngle", "def : Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C : Elements.Point) => Exists fun (D : Elements.Point) => And (Elements.Between A B D) (And (Not (Elements.Collinear A B C)) (Eq (Elements.ang A B C) (Elements.ang C B D)))"),
  ("Kind", "inductive : Type"),
  ("Kind.angle", "constructor : Elements.Kind"),
  ("Kind.area", "constructor : Elements.Kind"),
  ("Kind.length", "constructor : Elements.Kind"),
  ("Length", "def : Type := Elements.Magnitude Elements.Kind.length"),
  ("Line", "opaque : Type"),
  ("LineMeetsCircle", "def : Elements.Line → Elements.Circle → Prop := fun (L : Elements.Line) (α : Elements.Circle) => Exists fun (A : Elements.Point) => Exists fun (B : Elements.Point) => And (Ne A B) (And (Elements.OnLine A L) (And (Elements.OnCircle A α) (And (Elements.OnLine B L) (Elements.OnCircle B α))))"),
  ("LinesMeet", "def : Elements.Line → Elements.Line → Prop := fun (L M : Elements.Line) => And (Ne L M) (Exists fun (A : Elements.Point) => And (Elements.OnLine A L) (Elements.OnLine A M))"),
  ("LocallyEqual", "def : Elements.Point → (Elements.Point → Prop) → (Elements.Point → Prop) → Prop := fun (A : Elements.Point) (R S : Elements.Point → Prop) => And (Elements.LocallyWithin A R S) (Elements.LocallyWithin A S R)"),
  ("LocallyLess", "def : Elements.Point → (Elements.Point → Prop) → (Elements.Point → Prop) → Prop := fun (A : Elements.Point) (R S : Elements.Point → Prop) => And (Elements.LocallyWithin A R S) (Elements.NearVertexOpen A fun (P : Elements.Point) => And (S P) (Not (R P)))"),
  ("LocallyWithin", "def : Elements.Point → (Elements.Point → Prop) → (Elements.Point → Prop) → Prop := fun (A : Elements.Point) (R S : Elements.Point → Prop) => Exists fun (γ : Elements.Circle) => And (Elements.Centre A γ) (∀ (P : Elements.Point), Elements.InsideCircle P γ → R P → S P)"),
  ("Magnitude", "def : Elements.Kind → Type := fun (k : Elements.Kind) => NonemptyType.type (Elements.MagnitudeImpl k)"),
  ("Magnitude.add", "opaque : {k : Elements.Kind} → Elements.Magnitude k → Elements.Magnitude k → Elements.Magnitude k"),
  ("Magnitude.lt", "opaque : {k : Elements.Kind} → Elements.Magnitude k → Elements.Magnitude k → Prop"),
  ("Magnitude.sum", "def : {k : Elements.Kind} → List (Elements.Magnitude k) → Elements.Magnitude k := fun {k : Elements.Kind} (x : List (Elements.Magnitude k)) => List.brecOn x Elements.Magnitude.sum._f"),
  ("Magnitude.sum._f", "def : {k : Elements.Kind} → (x : List (Elements.Magnitude k)) → List.below x → Elements.Magnitude k := fun {k : Elements.Kind} (x : List (Elements.Magnitude k)) (f : List.below x) => Elements.Magnitude.sum.match_1 (fun (x : List (Elements.Magnitude k)) => List.below x → Elements.Magnitude k) x (fun (_ : Unit) (x : List.below List.nil) => 0) (fun (a : Elements.Magnitude k) (as : List (Elements.Magnitude k)) (x : List.below (List.cons a as)) => HAdd.hAdd a x.1) f"),
  ("Magnitude.sum.match_1", "def : {k : Elements.Kind} → (motive : List (Elements.Magnitude k) → Sort u_1) → (x : List (Elements.Magnitude k)) → (Unit → motive List.nil) → ((a : Elements.Magnitude k) → (as : List (Elements.Magnitude k)) → motive (List.cons a as)) → motive x := fun {k : Elements.Kind} (motive : List (Elements.Magnitude k) → Sort u_1) (x : List (Elements.Magnitude k)) (h_1 : Unit → motive List.nil) (h_2 : (a : Elements.Magnitude k) → (as : List (Elements.Magnitude k)) → motive (List.cons a as)) => List.casesOn x (h_1 Unit.unit) fun (head : Elements.Magnitude k) (tail : List (Elements.Magnitude k)) => h_2 head tail"),
  ("Magnitude.zero", "opaque : {k : Elements.Kind} → Elements.Magnitude k"),
  ("MagnitudeImpl", "opaque : Elements.Kind → NonemptyType"),
  ("MixedAngle", "inductive : Type"),
  ("MixedAngle.Exceeds", "def : Elements.MixedAngle → Elements.Point → Elements.Point → Prop := fun (m : Elements.MixedAngle) (B C : Elements.Point) => And (Not (Elements.Collinear B (Elements.MixedAngle.vertex m) C)) (Elements.LocallyLess (Elements.MixedAngle.vertex m) (Elements.WithinAngle B (Elements.MixedAngle.vertex m) C) (Elements.MixedAngle.region m))"),
  ("MixedAngle.FallsShort", "def : Elements.MixedAngle → Elements.Point → Elements.Point → Prop := fun (m : Elements.MixedAngle) (B C : Elements.Point) => And (Not (Elements.Collinear B (Elements.MixedAngle.vertex m) C)) (And (Elements.NearVertexOpen (Elements.MixedAngle.vertex m) (Elements.MixedAngle.region m)) (Elements.LocallyLess (Elements.MixedAngle.vertex m) (Elements.MixedAngle.region m) (Elements.WithinAngle B (Elements.MixedAngle.vertex m) C)))"),
  ("MixedAngle.WellFormed", "def : Elements.MixedAngle → Prop := fun (x : Elements.MixedAngle) => Elements.MixedAngle.vertex.match_1 (fun (x : Elements.MixedAngle) => Prop) x (fun (A B : Elements.Point) (α : Elements.Circle) (S : Elements.Point) => And (Elements.OnCircle A α) (And (Exists fun (P : Elements.Point) => And (Elements.OnRay P A B) (Elements.InsideCircle P α)) (Not (Elements.Collinear A B S)))) fun (A E : Elements.Point) (α : Elements.Circle) (B : Elements.Point) => And (Elements.OnCircle A α) (And (Elements.Touches A E α) (And (Exists fun (P : Elements.Point) => And (Elements.OnRay P A B) (Elements.InsideCircle P α)) (Not (Elements.Collinear A E B))))"),
  ("MixedAngle.casesOn", "def : {motive : Elements.MixedAngle → Sort u} → (t : Elements.MixedAngle) → ((A B : Elements.Point) → (α : Elements.Circle) → (S : Elements.Point) → motive (Elements.MixedAngle.ofSegment A B α S)) → ((A E : Elements.Point) → (α : Elements.Circle) → (B : Elements.Point) → motive (Elements.MixedAngle.ofContact A E α B)) → motive t := fun {motive : Elements.MixedAngle → Sort u} (t : Elements.MixedAngle) (ofSegment : (A B : Elements.Point) → (α : Elements.Circle) → (S : Elements.Point) → motive (Elements.MixedAngle.ofSegment A B α S)) (ofContact : (A E : Elements.Point) → (α : Elements.Circle) → (B : Elements.Point) → motive (Elements.MixedAngle.ofContact A E α B)) => Elements.MixedAngle.rec (fun (A B : Elements.Point) (α : Elements.Circle) (S : Elements.Point) => ofSegment A B α S) (fun (A E : Elements.Point) (α : Elements.Circle) (B : Elements.Point) => ofContact A E α B) t"),
  ("MixedAngle.ofContact", "constructor : Elements.Point → Elements.Point → Elements.Circle → Elements.Point → Elements.MixedAngle"),
  ("MixedAngle.ofSegment", "constructor : Elements.Point → Elements.Point → Elements.Circle → Elements.Point → Elements.MixedAngle"),
  ("MixedAngle.rec", "recursor : {motive : Elements.MixedAngle → Sort u} → ((A B : Elements.Point) → (α : Elements.Circle) → (S : Elements.Point) → motive (Elements.MixedAngle.ofSegment A B α S)) → ((A E : Elements.Point) → (α : Elements.Circle) → (B : Elements.Point) → motive (Elements.MixedAngle.ofContact A E α B)) → (t : Elements.MixedAngle) → motive t"),
  ("MixedAngle.region", "def : Elements.MixedAngle → Elements.Point → Prop := fun (x : Elements.MixedAngle) => Elements.MixedAngle.vertex.match_1 (fun (x : Elements.MixedAngle) => Elements.Point → Prop) x (fun (A B : Elements.Point) (α : Elements.Circle) (S P : Elements.Point) => And (Elements.SameSideOf P S A B) (Elements.InsideCircle P α)) fun (A E : Elements.Point) (α : Elements.Circle) (B P : Elements.Point) => And (Elements.WithinAngle E A B P) (Elements.OutsideCircle P α)"),
  ("MixedAngle.vertex", "def : Elements.MixedAngle → Elements.Point := fun (x : Elements.MixedAngle) => Elements.MixedAngle.vertex.match_1 (fun (x : Elements.MixedAngle) => Elements.Point) x (fun (A B : Elements.Point) (α : Elements.Circle) (S : Elements.Point) => A) fun (A E : Elements.Point) (α : Elements.Circle) (B : Elements.Point) => A"),
  ("MixedAngle.vertex.match_1", "def : (motive : Elements.MixedAngle → Sort u_1) → (x : Elements.MixedAngle) → ((A B : Elements.Point) → (α : Elements.Circle) → (S : Elements.Point) → motive (Elements.MixedAngle.ofSegment A B α S)) → ((A E : Elements.Point) → (α : Elements.Circle) → (B : Elements.Point) → motive (Elements.MixedAngle.ofContact A E α B)) → motive x := fun (motive : Elements.MixedAngle → Sort u_1) (x : Elements.MixedAngle) (h_1 : (A B : Elements.Point) → (α : Elements.Circle) → (S : Elements.Point) → motive (Elements.MixedAngle.ofSegment A B α S)) (h_2 : (A E : Elements.Point) → (α : Elements.Circle) → (B : Elements.Point) → motive (Elements.MixedAngle.ofContact A E α B)) => Elements.MixedAngle.casesOn x (fun (A B : Elements.Point) (α : Elements.Circle) (S : Elements.Point) => h_1 A B α S) fun (A E : Elements.Point) (α : Elements.Circle) (B : Elements.Point) => h_2 A E α B"),
  ("NearVertexOpen", "def : Elements.Point → (Elements.Point → Prop) → Prop := fun (A : Elements.Point) (R : Elements.Point → Prop) => ∀ (γ : Elements.Circle), Elements.Centre A γ → Exists fun (P : Elements.Point) => And (Elements.InsideCircle P γ) (Elements.Surrounds R P)"),
  ("OnArc", "def : Elements.Point → Elements.Arc → Prop := fun (P : Elements.Point) (a : Elements.Arc) => And (Elements.OnCircle P (Elements.Arc.circle a)) (Elements.OnSideOrLine P (Elements.Arc.K a) (Elements.Arc.B a) (Elements.Arc.C a))"),
  ("OnCircle", "opaque : Elements.Point → Elements.Circle → Prop"),
  ("OnFiniteLine", "def : Elements.Point → Elements.Point → Elements.Point → Prop := fun (Y P Q : Elements.Point) => Or (Eq Y P) (Or (Eq Y Q) (Elements.Between P Y Q))"),
  ("OnLine", "opaque : Elements.Point → Elements.Line → Prop"),
  ("OnOrInsideTriangle", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (Y A B C : Elements.Point) => Or (Elements.InsideTriangle Y A B C) (Or (Elements.Between A Y B) (Or (Elements.Between B Y C) (Or (Elements.Between C Y A) (Or (Eq Y A) (Or (Eq Y B) (Eq Y C))))))"),
  ("OnRay", "def : Elements.Point → Elements.Point → Elements.Point → Prop := fun (P A B : Elements.Point) => And (Ne A B) (And (Ne P A) (And (Elements.Collinear A B P) (Not (Elements.Between P A B))))"),
  ("OnSideOrLine", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (P K B C : Elements.Point) => Or (Elements.SameSideOf P K B C) (Elements.Collinear B C P)"),
  ("OppositeSides", "def : Elements.Point → Elements.Point → Elements.Line → Prop := fun (A B : Elements.Point) (L : Elements.Line) => And (Not (Elements.OnLine A L)) (And (Not (Elements.OnLine B L)) (Not (Elements.SameSide A B L)))"),
  ("OppositeSidesOf", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (P Q A B : Elements.Point) => And (Ne A B) (∀ (L : Elements.Line), Elements.OnLine A L → Elements.OnLine B L → Elements.OppositeSides P Q L)"),
  ("OutsideCircle", "def : Elements.Point → Elements.Circle → Prop := fun (A : Elements.Point) (α : Elements.Circle) => And (Not (Elements.InsideCircle A α)) (Not (Elements.OnCircle A α))"),
  ("Parallel", "def : Elements.Line → Elements.Line → Prop := fun (L M : Elements.Line) => And (Ne L M) (Not (Exists fun (P : Elements.Point) => And (Elements.OnLine P L) (Elements.OnLine P M)))"),
  ("Parallelogram", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C D : Elements.Point) => And (Elements.AreParallel A B C D) (Elements.AreParallel B C D A)"),
  ("Places", "def : (Elements.Point → Elements.Point) → (Elements.Point → Prop) → (Elements.Point → Prop) → Prop := fun (f : Elements.Point → Elements.Point) (S T : Elements.Point → Prop) => And (∀ (P : Elements.Point), S P → T (f P)) (And (∀ (Q : Elements.Point), T Q → Exists fun (P : Elements.Point) => And (S P) (Eq (f P) Q)) (∀ (P Q : Elements.Point), S P → S Q → Eq (Elements.len (f P) (f Q)) (Elements.len P Q)))"),
  ("Point", "opaque : Type"),
  ("Rectangle", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C D : Elements.Point) => And (Elements.Parallelogram A B C D) (And (Eq (Elements.ang D A B) Elements.rightAngle) (And (Eq (Elements.ang A B C) Elements.rightAngle) (And (Eq (Elements.ang B C D) Elements.rightAngle) (Eq (Elements.ang C D A) Elements.rightAngle))))"),
  ("Rectilineal", "structure : Type"),
  ("Rectilineal.area", "def : Elements.Rectilineal → Elements.Area := fun (R : Elements.Rectilineal) => Elements.Magnitude.sum (List.map (fun (t : Prod Elements.Point (Prod Elements.Point Elements.Point)) => Elements.area (Prod.fst t) (Prod.fst (Prod.snd t)) (Prod.snd (Prod.snd t))) (Elements.Rectilineal.pieces R))"),
  ("Rectilineal.mk", "constructor : (pieces : List (Prod Elements.Point (Prod Elements.Point Elements.Point))) → Elements.Fitted pieces → Elements.Rectilineal"),
  ("Rectilineal.pieces", "def : Elements.Rectilineal → List (Prod Elements.Point (Prod Elements.Point Elements.Point)) := fun (self : Elements.Rectilineal) => self.1"),
  ("SameCircle", "def : Elements.Circle → Elements.Circle → Prop := fun (α β : Elements.Circle) => ∀ (X : Elements.Point), Iff (Elements.OnCircle X α) (Elements.OnCircle X β)"),
  ("SameSide", "opaque : Elements.Point → Elements.Point → Elements.Line → Prop"),
  ("SameSideOf", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (P Q A B : Elements.Point) => And (Ne A B) (∀ (L : Elements.Line), Elements.OnLine A L → Elements.OnLine B L → Elements.SameSide P Q L)"),
  ("Square", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C D : Elements.Point) => And (Eq (Elements.len A B) (Elements.len B C)) (And (Eq (Elements.len B C) (Elements.len C D)) (And (Eq (Elements.len C D) (Elements.len D A)) (And (Eq (Elements.ang D A B) Elements.rightAngle) (And (Eq (Elements.ang A B C) Elements.rightAngle) (And (Eq (Elements.ang B C D) Elements.rightAngle) (And (Eq (Elements.ang C D A) Elements.rightAngle) (And (And (Ne A B) (∀ (L : Elements.Line), Elements.OnLine A L → Elements.OnLine B L → Elements.SameSide C D L)) (And (And (Ne B C) (∀ (L : Elements.Line), Elements.OnLine B L → Elements.OnLine C L → Elements.SameSide D A L)) (And (And (Ne C D) (∀ (L : Elements.Line), Elements.OnLine C L → Elements.OnLine D L → Elements.SameSide A B L)) (And (Ne D A) (∀ (L : Elements.Line), Elements.OnLine D L → Elements.OnLine A L → Elements.SameSide B C L)))))))))))"),
  ("Surrounds", "def : (Elements.Point → Prop) → Elements.Point → Prop := fun (R : Elements.Point → Prop) (P : Elements.Point) => Exists fun (δ : Elements.Circle) => And (Elements.Centre P δ) (∀ (Q : Elements.Point), Elements.InsideCircle Q δ → R Q)"),
  ("Touches", "def : Elements.Point → Elements.Point → Elements.Circle → Prop := fun (A B : Elements.Point) (α : Elements.Circle) => And (Ne A B) (∀ (L : Elements.Line), Elements.OnLine A L → Elements.OnLine B L → And (Exists fun (P : Elements.Point) => And (Elements.OnLine P L) (Elements.OnCircle P α)) (Not (Elements.LineMeetsCircle L α)))"),
  ("TouchesExternallyAt", "def : Elements.Circle → Elements.Circle → Elements.Point → Prop := fun (α β : Elements.Circle) (C : Elements.Point) => And (Elements.OnCircle C α) (And (Elements.OnCircle C β) (And (Not (Elements.SameCircle α β)) (Elements.Touching.Near C fun (P : Elements.Point) => Elements.InsideCircle P α → Not (Elements.InsideCircle P β))))"),
  ("TouchesInternallyAt", "def : Elements.Circle → Elements.Circle → Elements.Point → Prop := fun (α β : Elements.Circle) (C : Elements.Point) => And (Elements.OnCircle C α) (And (Elements.OnCircle C β) (And (Not (Elements.SameCircle α β)) (Elements.Touching.Near C fun (P : Elements.Point) => Elements.OnCircle P β → Not (Elements.OutsideCircle P α))))"),
  ("Touching.Near", "def : Elements.Point → (Elements.Point → Prop) → Prop := fun (C : Elements.Point) (p : Elements.Point → Prop) => Exists fun (γ : Elements.Circle) => And (Elements.Centre C γ) (∀ (P : Elements.Point), Elements.InsideCircle P γ → p P)"),
  ("Triangle", "def : Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C : Elements.Point) => Not (Elements.Collinear A B C)"),
  ("WithinAngle", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Prop := fun (B A C P : Elements.Point) => And (Elements.SameSideOf P C A B) (Elements.SameSideOf P B A C)"),
  ("ang", "opaque : Elements.Point → Elements.Point → Elements.Point → Elements.Angle"),
  ("angleAtCentre", "def : Elements.Circle → Elements.Point → Elements.Point → Elements.Point → Elements.Angle := fun (α : Elements.Circle) (B K C : Elements.Point) => Classical.epsilon fun (x : Elements.Angle) => Exists fun (E : Elements.Point) => Exists fun (A : Elements.Point) => Exists fun (F : Elements.Point) => And (Elements.Centre E α) (And (Elements.OnCircle A α) (And (Elements.OnCircle F α) (And (Elements.Between A E F) (And (Elements.OppositeSidesOf A K B C) (And (Elements.SameSideOf F K B C) (Eq x (HAdd.hAdd (Elements.ang B E F) (Elements.ang F E C))))))))"),
  ("area", "opaque : Elements.Point → Elements.Point → Elements.Point → Elements.Area"),
  ("circumference", "def : Elements.Circle → Elements.Point → Elements.Point → Elements.Point → Elements.Angle := fun (α : Elements.Circle) (B K C : Elements.Point) => Classical.epsilon fun (x : Elements.Angle) => Exists fun (A : Elements.Point) => And (Elements.OnCircle A α) (And (Elements.OppositeSidesOf A K B C) (Eq x (HAdd.hAdd (Elements.ang B A C) (Elements.ang B A C))))"),
  ("endOf", "def : Elements.Point → List Elements.Point → Elements.Point := fun (B : Elements.Point) (x : List Elements.Point) => List.brecOn (motive := fun (x : List Elements.Point) => Elements.Point → Elements.Point) x Elements.endOf._f B"),
  ("endOf._f", "def : (x : List Elements.Point) → List.below (motive := fun (x : List Elements.Point) => Elements.Point → Elements.Point) x → Elements.Point → Elements.Point := fun (x : List Elements.Point) (f : List.below (motive := fun (x : List Elements.Point) => Elements.Point → Elements.Point) x) (B : Elements.Point) => Elements.endOf.match_1 (fun (x : List Elements.Point) => List.below (motive := fun (x : List Elements.Point) => Elements.Point → Elements.Point) x → Elements.Point) x (fun (_ : Unit) (x : List.below (motive := fun (x : List Elements.Point) => Elements.Point → Elements.Point) List.nil) => B) (fun (p : Elements.Point) (ps : List Elements.Point) (x : List.below (motive := fun (x : List Elements.Point) => Elements.Point → Elements.Point) (List.cons p ps)) => x.1 p) f"),
  ("endOf.match_1", "def : (motive : List Elements.Point → Sort u_1) → (x : List Elements.Point) → (Unit → motive List.nil) → ((p : Elements.Point) → (ps : List Elements.Point) → motive (List.cons p ps)) → motive x := fun (motive : List Elements.Point → Sort u_1) (x : List Elements.Point) (h_1 : Unit → motive List.nil) (h_2 : (p : Elements.Point) → (ps : List Elements.Point) → motive (List.cons p ps)) => List.casesOn x (h_1 Unit.unit) fun (head : Elements.Point) (tail : List Elements.Point) => h_2 head tail"),
  ("instAddMagnitude", "instance : {k : Elements.Kind} → Add (Elements.Magnitude k) := fun {k : Elements.Kind} => Add.mk Elements.Magnitude.add"),
  ("instLEMagnitude", "instance : {k : Elements.Kind} → LE (Elements.Magnitude k) := fun {k : Elements.Kind} => LE.mk fun (a b : Elements.Magnitude k) => Not (LT.lt b a)"),
  ("instLTMagnitude", "instance : {k : Elements.Kind} → LT (Elements.Magnitude k) := fun {k : Elements.Kind} => LT.mk Elements.Magnitude.lt"),
  ("instNonemptyMagnitude", "instance : ∀ {k : Elements.Kind}, Nonempty (Elements.Magnitude k) := fun {k : Elements.Kind} => Subtype.property (Elements.MagnitudeImpl k)"),
  ("instOfNatMagnitudeOfNatNat", "instance : {k : Elements.Kind} → OfNat (Elements.Magnitude k) 0 := fun {k : Elements.Kind} => OfNat.mk Elements.Magnitude.zero"),
  ("len", "opaque : Elements.Point → Elements.Point → Elements.Length"),
  ("quadArea", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Elements.Area := fun (A B C D : Elements.Point) => HAdd.hAdd (Elements.area A B C) (Elements.area A C D)"),
  ("rect", "def : Elements.Point → Elements.Point → Elements.Point → Elements.Point → Elements.Area := fun (A B C D : Elements.Point) => Classical.epsilon (Elements.Contain (Elements.len A B) (Elements.len C D))"),
  ("rightAngle", "opaque : Elements.Angle"),
  ("segments", "def : List Elements.Point → List (Prod Elements.Point Elements.Point) := fun (x : List Elements.Point) => List.brecOn x Elements.segments._f"),
  ("segments._f", "def : (x : List Elements.Point) → List.below x → List (Prod Elements.Point Elements.Point) := fun (x : List Elements.Point) (f : List.below x) => Elements.segments.match_1 (fun (x : List Elements.Point) => List.below x → List (Prod Elements.Point Elements.Point)) x (fun (p q : Elements.Point) (rest : List Elements.Point) (x : List.below (List.cons p (List.cons q rest))) => List.cons (Prod.mk p q) x.1) (fun (x : List Elements.Point) (x_1 : List.below x) => List.nil) f"),
  ("segments._sparseCasesOn_1", "def : {α : Type u} → {motive : List α → Sort u_1} → (t : List α) → ((head : α) → (tail : List α) → motive (List.cons head tail)) → (Nat.hasNotBit 2 (List.ctorIdx t) → motive t) → motive t := fun {α : Type u} {motive : List α → Sort u_1} (t : List α) (cons : (head : α) → (tail : List α) → motive (List.cons head tail)) => List.rec (motive := fun (t : List α) => (Nat.hasNotBit 2 (List.ctorIdx t) → motive t) → motive t) (fun («else» : Nat.hasNotBit 2 (List.ctorIdx List.nil) → motive List.nil) => «else» ⋯) (fun (head : α) (tail : List α) (tail_ih : (Nat.hasNotBit 2 (List.ctorIdx tail) → motive tail) → motive tail) («else» : Nat.hasNotBit 2 (List.ctorIdx (List.cons head tail)) → motive (List.cons head tail)) => cons head tail) t"),
  ("segments.match_1", "def : (motive : List Elements.Point → Sort u_1) → (x : List Elements.Point) → ((p q : Elements.Point) → (rest : List Elements.Point) → motive (List.cons p (List.cons q rest))) → ((x : List Elements.Point) → motive x) → motive x := fun (motive : List Elements.Point → Sort u_1) (x : List Elements.Point) (h_1 : (p q : Elements.Point) → (rest : List Elements.Point) → motive (List.cons p (List.cons q rest))) (h_2 : (x : List Elements.Point) → motive x) => Elements.segments._sparseCasesOn_1 x (fun (head : Elements.Point) (tail : List Elements.Point) => Elements.segments._sparseCasesOn_1 tail (fun (head_1 : Elements.Point) (tail : List Elements.Point) => h_1 head head_1 tail) fun (h : Nat.hasNotBit 2 (List.ctorIdx tail)) => h_2 (List.cons head tail)) fun (h : Nat.hasNotBit 2 (List.ctorIdx x)) => h_2 x"),
  ("sq", "def : Elements.Point → Elements.Point → Elements.Area := fun (A B : Elements.Point) => Elements.rect A B A B"),
  ("standing", "def : Elements.Circle → Elements.Point → Elements.Point → Elements.Point → Elements.Angle := fun (α : Elements.Circle) (B A C : Elements.Point) => Classical.epsilon fun (x : Elements.Angle) => Exists fun (X : Elements.Point) => And (Elements.OnCircle X α) (And (Elements.SameSideOf X A B C) (Eq x (HAdd.hAdd (Elements.ang B X C) (Elements.ang B X C))))"),
  ("triples", "def : List Elements.Point → List (Prod Elements.Point (Prod Elements.Point Elements.Point)) := fun (x : List Elements.Point) => List.brecOn x Elements.triples._f"),
  ("triples._f", "def : (x : List Elements.Point) → List.below x → List (Prod Elements.Point (Prod Elements.Point Elements.Point)) := fun (x : List Elements.Point) (f : List.below x) => Elements.triples.match_1 (fun (x : List Elements.Point) => List.below x → List (Prod Elements.Point (Prod Elements.Point Elements.Point))) x (fun (p q r : Elements.Point) (rest : List Elements.Point) (x : List.below (List.cons p (List.cons q (List.cons r rest)))) => List.cons (Prod.mk p (Prod.mk q r)) x.1) (fun (x : List Elements.Point) (x_1 : List.below x) => List.nil) f"),
  ("triples.match_1", "def : (motive : List Elements.Point → Sort u_1) → (x : List Elements.Point) → ((p q r : Elements.Point) → (rest : List Elements.Point) → motive (List.cons p (List.cons q (List.cons r rest)))) → ((x : List Elements.Point) → motive x) → motive x := fun (motive : List Elements.Point → Sort u_1) (x : List Elements.Point) (h_1 : (p q r : Elements.Point) → (rest : List Elements.Point) → motive (List.cons p (List.cons q (List.cons r rest)))) (h_2 : (x : List Elements.Point) → motive x) => Elements.segments._sparseCasesOn_1 x (fun (head : Elements.Point) (tail : List Elements.Point) => Elements.segments._sparseCasesOn_1 tail (fun (head_1 : Elements.Point) (tail : List Elements.Point) => Elements.segments._sparseCasesOn_1 tail (fun (head_2 : Elements.Point) (tail : List Elements.Point) => h_1 head head_1 head_2 tail) fun (h : Nat.hasNotBit 2 (List.ctorIdx tail)) => h_2 (List.cons head (List.cons head_1 tail))) fun (h : Nat.hasNotBit 2 (List.ctorIdx tail)) => h_2 (List.cons head tail)) fun (h : Nat.hasNotBit 2 (List.ctorIdx x)) => h_2 x")]
-- END GENERATED

/-- Lean's own logical foundations: the contract allows them beneath any entry. -/
def logical : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- As Certificate/Facts.lean prints a statement: every name written out, no notation, one line. -/
def printOptions (o : Options) : Options :=
  o |>.setBool `pp.notation false |>.setBool `pp.fullNames true
    |>.setBool `pp.funBinderTypes true |>.setBool `pp.fieldNotation false
    |>.setBool `pp.structureInstances false |>.set `format.width (100000 : Nat)

def oneLine (s : String) : String := Id.run do
  let mut out := ""
  let mut space := false
  for c in s.toList do
    if c.isWhitespace then space := true
    else
      if space && !out.isEmpty then out := out.push ' '
      out := out.push c
      space := false
  return out

def printExpr (e : Expr) : MetaM String := withOptions printOptions do
  return oneLine ((← Meta.ppExpr e).pretty 100000)

/-- `Elements.BookI.Prop1` ↦ `BookI.Prop1`, as facts.json writes a name. -/
def nameStr (n : Name) : String := n.toString.replace "Elements." ""

/-- The kind of a word, as Facts.lean's `kindOf`. -/
def kindOf (env : Environment) (ci : ConstantInfo) : String :=
  if Meta.isInstanceCore env ci.name then "instance" else
  match ci with
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => if isStructure env ci.name then "structure" else "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quotient"

/-- The module that declares `n` (`none` for this file). -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

def isToolchain (m : Name) : Bool := [`Init, `Std, `Lean].any (·.isPrefixOf m)
def isLaterBook (m : Name) : Bool := (`Elements.BookII).isPrefixOf m || (`Elements.BookIII).isPrefixOf m

/-- Everything a declaration mentions: its type, its value (a proof, an opaque's hidden value), an inductive
type's constructors. The places `collectAxioms` looks (Facts.lean's `mentions`). -/
def mentions (ci : ConstantInfo) : Array Name := Id.run do
  let mut used := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
  if let .inductInfo v := ci then used := used ++ v.ctors.toArray
  return used

/-- Recognize precisely the 48 proposition names, without treating descendants as propositions. -/
def propositionNumber? (n : Name) : Option Nat := do
  let .str p s := n | none
  unless p == `Elements.BookI do none
  let i ← (s.drop 4).toString.toNat?
  if 1 ≤ i && i ≤ 48 && s == s!"Prop{i}" then some i else none

/-- A proposition or any of its descendants belongs to that proposition's citation number. -/
def citationNumber? (n : Name) : Option Nat :=
  match propositionNumber? n with
  | some i => some i
  | none => match n with
    | .anonymous => none
    | .str p _ | .num p _ => citationNumber? p

def postulate5Name : Name := `Elements.Postulate5
def superpositionName : Name := `Elements.Tacit.superposition

structure EntryRegion where
  entered : Nat := 0
  superpositionUser : Option Name := none
  laterCitation : Option (Name × Nat) := none
  unreadable : Option Name := none

/-- Walk once per entry. Record a proposition when met, but enter only the root proposition;
descendants and helpers remain traversable. Direct superposition use examines only type and value. -/
def entryRegion (env : Environment) (root : Name) (number : Option Nat) : EntryRegion := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut result : EntryRegion := {}
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some i := citationNumber? (privateToUserName c) then
      if number.any (· < i) && result.laterCitation.isNone then
        result := { result with laterCitation := some (c, i) }
    if c != root && (propositionNumber? c).isSome then continue
    match moduleOf? env c with
    | some m =>
      if isToolchain m || !(`Elements).isPrefixOf m then continue
    | none =>
      if result.unreadable.isNone then result := { result with unreadable := some c }
      continue
    let some ci := env.find? c | do
      if result.unreadable.isNone then result := { result with unreadable := some c }
      continue
    result := { result with entered := result.entered + 1 }
    if c != superpositionName && result.superpositionUser.isNone &&
        (ci.type.getUsedConstants.contains superpositionName ||
         (ci.value? (allowOpaque := true)).any (fun v => v.getUsedConstants.contains superpositionName)) then
      result := { result with superpositionUser := some c }
    for d in mentions ci do
      unless seen.contains d do todo := todo.push d
  if result.entered == 0 && result.unreadable.isNone then
    result := { result with unreadable := some root }
  return result

/-- Every constant beneath `root` (through `mentions`), stopping at Lean's own modules; with the first
constant met from a later book's module and the first from a module that is neither `Elements` nor Lean's. -/
def beneath (env : Environment) (root : Name) : Nat × Option Name × Option (Name × Name) := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  let mut later : Option Name := none
  let mut foreign : Option (Name × Name) := none
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    match moduleOf? env c with
    | some m =>
      if isToolchain m then continue
      if !(`Elements).isPrefixOf m then
        if foreign.isNone then foreign := some (c, m)
        continue
      if isLaterBook m && later.isNone then later := some c
    | none => pure ()
    let some ci := env.find? c | continue
    for d in mentions ci do
      unless seen.contains d do todo := todo.push d
  return (seen.size, later, foreign)

/-- The words a statement reaches, as Facts.lean's `vocabulary` with one root: from the constants of its
type, through every word's type, a definition's value and an inductive's constructors; stopping at Lean's own
constants and at the axioms. -/
def vocabulary (env : Environment) (root : Name) : Array Name := Id.run do
  let mut todo : Array Name := #[]
  if let some ci := env.find? root then todo := todo ++ ci.type.getUsedConstants
  let mut seen : NameSet := {}
  let mut words : Array Name := #[]
  while h : todo.size > 0 do
    let c := todo.back
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some m := moduleOf? env c then
      unless (`Elements).isPrefixOf m do continue
    let some ci := env.find? c | continue
    if ci.isAxiom then continue
    words := words.push c
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
  return words

/-- One line of the table. -/
def line (cond ref verdict evidence : String) : String :=
  s!"RELEASE-I {cond} {ref} {verdict} {evidence}"

def clip (s : String) (n : Nat := 160) : String :=
  if s.length ≤ n then s else (s.take n).toString ++ "…"

/-- The first place two strings differ, for the evidence of a RED. -/
def firstDiff (a b : String) : String := Id.run do
  let xs := a.toList
  let ys := b.toList
  let mut i := 0
  while i < xs.length && i < ys.length && xs[i]! == ys[i]! do i := i + 1
  return s!"at char {i}: now «{clip ((a.drop (i - min i 20)).toString) 80}» frozen «{clip ((b.drop (i - min i 20)).toString) 80}»"

end ReleaseI

open ReleaseI in
run_cmd do
  let env ← getEnv
  IO.println s!"RELEASE-I DATA {provenance}"
  /- The entries Lean has: the 48 propositions, their porisms, Book I's companions. -/
  let mut actual : Array (String × Name) := #[]
  for i in [1:49] do
    let p := `Elements.BookI ++ Name.mkSimple s!"Prop{i}"
    if env.contains p then
      actual := actual.push (s!"I.{i}", p)
      let por := Name.str p "porism"
      if env.contains por then actual := actual.push (s!"I.{i} Por.", por)
  for (c, r) in Elements.companions do
    if (`Elements.BookI).isPrefixOf c then actual := actual.push (r, c)
  let frozenNames : NameSet := NameSet.ofList (frozenEntries.map fun (_, n, _, _) => n.toName)
  let actualNames : NameSet := NameSet.ofList (actual.map (·.2)).toList
  let admitted : Std.HashMap String Unit := Std.HashMap.ofList (admittedAxioms.map (·, ()))
  let axTypes : Std.HashMap String String := Std.HashMap.ofList contractAxiomTypes
  let words : Std.HashMap String String := Std.HashMap.ofList frozenWords
  let mut wordCache : Std.HashMap Name String := {}
  let mut boundaryEntries := 0
  let mut superpositionEntries := 0
  let mut citationEntries := 0
  let mut reds : Nat := 0
  let mut tally : Std.HashMap String (Nat × Nat) := {}
  let bump (t : Std.HashMap String (Nat × Nat)) (cond : String) (ok : Bool) :=
    let (g, r) := t.getD cond (0, 0)
    t.insert cond (if ok then (g + 1, r) else (g, r + 1))
  /- L2: the set of entries. An entry Lean has that the frozen list does not is RED (its statement was
     never frozen); one the frozen list has that Lean lacks is RED below. -/
  for (r, n) in actual do
    unless frozenNames.contains n do
      IO.println (line "L2" r "RED" s!"{n} is an entry of Book I that the frozen tree does not have (a new statement is read and approved first)")
      reds := reds + 1
      tally := bump tally "L2" false
  /- Every frozen entry, each condition. -/
  for (ref, nm, _kind, stmt) in frozenEntries do
    let n := nm.toName
    let some ci := env.find? n | do
      IO.println (line "L2" ref "RED" s!"{nm} is not declared in the built edition")
      reds := reds + 1
      tally := bump tally "L2" false
      continue
    unless actualNames.contains n do
      IO.println (line "L2" ref "RED" s!"{nm} is declared but is not an entry of the certificate (not in Elements.companions)")
      reds := reds + 1
      tally := bump tally "L2" false
      continue
    IO.println (line "L2" ref "GREEN" s!"{nm} declared and listed")
    tally := bump tally "L2" true
    let axs ← collectAxioms n
    -- the proposition the entry belongs to: `Prop15.porism` ↦ 15, `Prop30.unique` ↦ 30, `Prop4` ↦ 4
    let number := citationNumber? n
    let region := entryRegion env n number
    -- L3 proved
    if axs.contains ``sorryAx then
      IO.println (line "L3" ref "RED" "sorryAx beneath it (collectAxioms)"); reds := reds + 1; tally := bump tally "L3" false
    else
      IO.println (line "L3" ref "GREEN" s!"no sorryAx; {axs.size} axioms beneath"); tally := bump tally "L3" true
    let euclid := axs.filter fun a => !logical.contains a && a != ``sorryAx
    -- L4 admitted
    let bad := euclid.filter fun a => !admitted.contains (nameStr a)
    let mut l4Bad : Array String := #[]
    unless bad.isEmpty do
      l4Bad := l4Bad.push s!"{bad.size} of {euclid.size} not admitted: {(bad.map nameStr).toList}"
    if number.any (fun i => i ≤ 28 || i == 31) then
      if !env.contains postulate5Name then
        l4Bad := l4Bad.push "p5-boundary: check cannot run: Elements.Postulate5 is not declared"
      else
        boundaryEntries := boundaryEntries + 1
        if axs.contains postulate5Name then
          l4Bad := l4Bad.push s!"p5-boundary: Postulate5 is beneath {ref}"
    if !env.contains superpositionName then
      l4Bad := l4Bad.push "superposition: check cannot run: Elements.Tacit.superposition is not declared"
    else if let some c := region.unreadable then
      l4Bad := l4Bad.push s!"superposition: check cannot run: cannot read region at {c}"
    else
      superpositionEntries := superpositionEntries + 1
      if ref != "I.4" && ref != "I.8" then
        if let some c := region.superpositionUser then
          l4Bad := l4Bad.push s!"superposition: {c} names Tacit.superposition directly (only I.4 and I.8 may)"
    if l4Bad.isEmpty then
      IO.println (line "L4" ref "GREEN" s!"all {euclid.size} axioms beneath are admitted by the contract"); tally := bump tally "L4" true
    else
      IO.println (line "L4" ref "RED" (String.intercalate "; " l4Bad.toList)); reds := reds + 1; tally := bump tally "L4" false
    -- L5 home
    let away := euclid.filter fun a => !((moduleOf? env a).any (`Elements.Foundations).isPrefixOf)
    if away.isEmpty then
      IO.println (line "L5" ref "GREEN" "every axiom beneath is declared under Elements.Foundations"); tally := bump tally "L5" true
    else
      IO.println (line "L5" ref "RED" s!"declared elsewhere: {(away.map fun a => s!"{a} in {moduleOf? env a}").toList}"); reds := reds + 1; tally := bump tally "L5" false
    -- L6 axiom-text
    let mut changed : Array String := #[]
    for a in euclid do
      let some aci := env.find? a | continue
      let now ← Elab.Command.liftTermElabM <| printExpr aci.type
      match axTypes.get? (nameStr a) with
      | some t => if t != now then changed := changed.push s!"{nameStr a} ({firstDiff now t})"
      | none => changed := changed.push s!"{nameStr a} (no row in the contract)"
    if changed.isEmpty then
      IO.println (line "L6" ref "GREEN" s!"every axiom beneath says what the contract holds ({euclid.size})"); tally := bump tally "L6" true
    else
      IO.println (line "L6" ref "RED" s!"{changed.size}: {clip (toString changed.toList) 600}"); reds := reds + 1; tally := bump tally "L6" false
    -- L7 statement
    let now ← Elab.Command.liftTermElabM <| printExpr ci.type
    if now == stmt then
      IO.println (line "L7" ref "GREEN" "statement prints as at the frozen tree"); tally := bump tally "L7" true
    else
      IO.println (line "L7" ref "RED" s!"statement changed {firstDiff now stmt}"); reds := reds + 1; tally := bump tally "L7" false
    -- L8 words
    let mut wbad : Array String := #[]
    let ws := vocabulary env n
    for w in ws do
      let printed ← match wordCache.get? w with
        | some s => pure s
        | none => do
          let some wci := env.find? w | pure ""
          let kind := kindOf env wci
          let ty ← Elab.Command.liftTermElabM <| printExpr wci.type
          let value ← match wci.value? (allowOpaque := true) with
            | some v => if kind == "def" || kind == "instance" then
                pure s!" := {← Elab.Command.liftTermElabM <| printExpr v}" else pure ""
            | none => pure ""
          pure s!"{kind} : {ty}{value}"
      wordCache := wordCache.insert w printed
      match words.get? (nameStr w) with
      | some s => if s != printed then wbad := wbad.push s!"{nameStr w} changed {firstDiff printed s}"
      | none => wbad := wbad.push s!"{nameStr w} is not in the frozen vocabulary"
    if wbad.isEmpty then
      IO.println (line "L8" ref "GREEN" s!"all {ws.size} words its statement reaches print as frozen"); tally := bump tally "L8" true
    else
      IO.println (line "L8" ref "RED" s!"{wbad.size} of {ws.size}: {clip (toString wbad.toList) 600}"); reds := reds + 1; tally := bump tally "L8" false
    -- L9 books: its module, that module's imports (transitively), and the modules beneath it
    let (size, later, foreign) := beneath env n
    if let some c := later then
      IO.println s!"RELEASE-I NOTE L9 {ref} the joint environment stores {c} in {moduleOf? env c} (a realized constant; Book I's module does not import it)"
    let home := moduleOf? env n
    let homeOk := home.any fun m => (`Elements.BookI).isPrefixOf m
    let mut seenM : NameSet := {}
    let mut todoM : Array Name := match home with | some m => #[m] | none => #[]
    let mut laterM : Option Name := none
    while h : todoM.size > 0 do
      let c := todoM.back
      todoM := todoM.pop
      if seenM.contains c then continue
      seenM := seenM.insert c
      if isLaterBook c && laterM.isNone then laterM := some c
      if let some i := env.header.moduleNames.idxOf? c then
        if h2 : i < env.header.moduleData.size then
          todoM := todoM ++ env.header.moduleData[i].imports.map (·.module)
    let mut l9Bad : Array String := #[]
    unless homeOk && laterM.isNone && foreign.isNone do
      l9Bad := l9Bad.push s!"declared in {home}; later-book module imported: {laterM}; foreign constant: {foreign}"
    if number.isSome then
      if let some c := region.unreadable then
        l9Bad := l9Bad.push s!"citation-order: check cannot run: cannot read region at {c}"
      else
        citationEntries := citationEntries + 1
        if let some (c, i) := region.laterCitation then
          l9Bad := l9Bad.push s!"citation-order: {c} beneath {ref} is of the later I.{i}"
    if l9Bad.isEmpty then
      IO.println (line "L9" ref "GREEN" s!"declared in {home}; {seenM.size} modules beneath it, none of Book II or III; {size} constants beneath, none from outside Elements/Lean"); tally := bump tally "L9" true
    else
      IO.println (line "L9" ref "RED" (String.intercalate "; " l9Bad.toList)); reds := reds + 1; tally := bump tally "L9" false
  /- L9, by modules: no module of Book I imports (transitively) a module of Book II or III. -/
  let names := env.header.moduleNames
  let mut importsOf : Std.HashMap Name (Array Name) := {}
  for i in [0:names.size] do
    if h : i < env.header.moduleData.size then
      importsOf := importsOf.insert names[i]! (env.header.moduleData[i].imports.map (·.module))
  let mut modBad : Array String := #[]
  let mut bookIMods := 0
  for m in names do
    unless (`Elements.BookI).isPrefixOf m && !(`Elements.BookII).isPrefixOf m && !(`Elements.BookIII).isPrefixOf m do continue
    bookIMods := bookIMods + 1
    let mut seen : NameSet := {}
    let mut todo : Array Name := #[m]
    while h : todo.size > 0 do
      let c := todo.back
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      if isLaterBook c then
        modBad := modBad.push s!"{m} imports {c}"
        break
      todo := todo ++ importsOf.getD c #[]
  if modBad.isEmpty then
    IO.println (line "L9" "modules" "GREEN" s!"{bookIMods} modules of Book I; none imports a module of Book II or III"); tally := bump tally "L9" true
  else
    IO.println (line "L9" "modules" "RED" s!"{modBad.toList}"); reds := reds + 1; tally := bump tally "L9" false
  /- How many entries each check applies to (from the frozen list), and on how many it ran: an entry missing from
     the edition, or one whose check cannot run (its line RED), is not counted as covered. -/
  let boundaryWanted := (frozenEntries.filter fun (_, nm, _, _) =>
    (citationNumber? nm.toName).any fun i => i ≤ 28 || i == 31).length
  let citationWanted := (frozenEntries.filter fun (_, nm, _, _) => (citationNumber? nm.toName).isSome).length
  IO.println s!"RELEASE-I NOTE p5-boundary covered {boundaryEntries} of {boundaryWanted} entries"
  IO.println s!"RELEASE-I NOTE superposition covered {superpositionEntries} of {frozenEntries.length} entries (I.4 and I.8 permitted)"
  IO.println s!"RELEASE-I NOTE citation-order covered {citationEntries} of {citationWanted} entries"
  for c in ["L2", "L3", "L4", "L5", "L6", "L7", "L8", "L9"] do
    let (g, r) := tally.getD c (0, 0)
    IO.println s!"RELEASE-I SUMMARY {c} {g} GREEN {r} RED"
  if reds > 0 then
    throwError m!"RELEASE-I: RED: {reds} failing lines; Book I is not releasable by its Lean conditions"
  else
    IO.println "RELEASE-I: GREEN: every Lean condition holds for every Book I entry"
