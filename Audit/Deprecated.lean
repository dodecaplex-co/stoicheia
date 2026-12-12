import Elements

/-!
# Deprecated names: their statements and their warnings

Tag `book-III` declares `Elements.Triangle.of_onCircle`,
`Elements.exists_onCircle_oppositeSidesOf` and `Elements.exists_onCircle_sameSideOf`, Book
Zero lemmas of `Elements.Figure.OnCircles` that main later removed, and
`Elements.area_eq_zero_of_collinear`, a Book Zero lemma of `Elements.Figure.Areas` that gave
way on 14 November 2026 to the rule of the same name, `Elements.Tacit.area_eq_zero_of_collinear`.
`Elements/Deprecated.lean` declares them again, deprecated: the three of
`Elements.Figure.OnCircles` each pointing to the corollary of III.2 that replaces it, and
`area_eq_zero_of_collinear` to the rule `Elements.Tacit.area_eq_zero_of_collinear` (docs/FORMALIZATION.md, section 2, "A released name stays, or is
deprecated first"). They live in the module `Elements.Deprecated`, which `import Elements`
brings in, as this file's import does, and no other module imports it, since Book Zero
cannot import III.2. At the tag every proposition's module reached them through
`Elements.Figure.Basics`; a citer who imports single modules now adds
`import Elements.Deprecated`.

For each name, two pins. The `#check` pin prints its signature, every binder by name,
implicit ones and hypotheses alike, so it pins that the alias is the statement `book-III`
released, its hypotheses' names included. The `example` states the old theorem's
hypotheses, named as at the tag, and applies the old name to them, as a citer outside the
repository would; its pin is Lean's warning, the whole of it, which names the replacement.
A change to either statement or to a hypothesis's name, a lost `deprecated` attribute or a
replacement renamed fails `lake build Audit`. The file sets no option: under
`warningAsError` the pinned warnings would become errors, which no audit pin may hold.
-/

namespace Audit

open Elements

/--
info: Elements.Triangle.of_onCircle {A B C : Point} {α : Circle} (hA : OnCircle A α) (hB : OnCircle B α) (hC : OnCircle C α)
  (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) : Triangle A B C
-/
#guard_msgs in
#check Elements.Triangle.of_onCircle

/--
info: Elements.exists_onCircle_oppositeSidesOf {B C K : Point} {α : Circle} (hB : OnCircle B α) (hC : OnCircle C α)
  (hK : Triangle B C K) : ∃ A, OnCircle A α ∧ OppositeSidesOf A K B C
-/
#guard_msgs in
#check Elements.exists_onCircle_oppositeSidesOf

/--
info: Elements.exists_onCircle_sameSideOf {B C K : Point} {α : Circle} (hB : OnCircle B α) (hC : OnCircle C α)
  (hK : Triangle B C K) : ∃ A, OnCircle A α ∧ SameSideOf A K B C
-/
#guard_msgs in
#check Elements.exists_onCircle_sameSideOf

/--
info: Elements.area_eq_zero_of_collinear {A B C : Point} (h : Collinear A B C) : △A B C = 0
-/
#guard_msgs in
#check Elements.area_eq_zero_of_collinear

/--
warning: `Elements.Triangle.of_onCircle` has been deprecated: Use `Elements.BookIII.Prop2.triangle` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.of_onCircle` to `BookIII.Prop2.triangle x`).

Hint: Replace the deprecated name:
  E̵l̵e̵m̵e̵n̵t̵s̵.̵T̵r̵i̵a̵n̵g̵l̵e̵.̵o̵f̵_̵o̵n̵C̵i̵r̵c̵l̵e̵B̲o̲o̲k̲I̲I̲I̲.̲P̲r̲o̲p̲2̲.̲t̲r̲i̲a̲n̲g̲l̲e̲
-/
#guard_msgs in
example {A B C : Point} {α : Circle} (hA : OnCircle A α) (hB : OnCircle B α)
    (hC : OnCircle C α) (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) : Triangle A B C :=
  Elements.Triangle.of_onCircle hA hB hC hAB hBC hAC

/--
warning: `Elements.exists_onCircle_oppositeSidesOf` has been deprecated: Use `Elements.BookIII.Prop2.oppositeSide` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.exists_onCircle_oppositeSidesOf` to `BookIII.Prop2.oppositeSide x`).

Hint: Replace the deprecated name:
  E̵l̵e̵m̵e̵n̵t̵s̵.̵e̵x̵i̵s̵t̵s̵_̵o̵n̵C̵i̵r̵c̵l̵e̵_̵o̵p̵p̵o̵s̵i̵t̵e̵S̵i̵d̵e̵s̵O̵f̵B̲o̲o̲k̲I̲I̲I̲.̲P̲r̲o̲p̲2̲.̲o̲p̲p̲o̲s̲i̲t̲e̲S̲i̲d̲e̲
-/
#guard_msgs in
example {B C K : Point} {α : Circle} (hB : OnCircle B α) (hC : OnCircle C α)
    (hK : Triangle B C K) : ∃ A : Point, OnCircle A α ∧ OppositeSidesOf A K B C :=
  Elements.exists_onCircle_oppositeSidesOf hB hC hK

/--
warning: `Elements.exists_onCircle_sameSideOf` has been deprecated: Use `Elements.BookIII.Prop2.sameSide` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.exists_onCircle_sameSideOf` to `BookIII.Prop2.sameSide x`).

Hint: Replace the deprecated name:
  E̵l̵e̵m̵e̵n̵t̵s̵.̵e̵x̵i̵s̵t̵s̵_̵o̵n̵C̵i̵r̵c̵l̵e̵_̵s̵a̵m̵e̵S̵i̵d̵e̵O̵f̵B̲o̲o̲k̲I̲I̲I̲.̲P̲r̲o̲p̲2̲.̲s̲a̲m̲e̲S̲i̲d̲e̲
-/
#guard_msgs in
example {B C K : Point} {α : Circle} (hB : OnCircle B α) (hC : OnCircle C α)
    (hK : Triangle B C K) : ∃ A : Point, OnCircle A α ∧ SameSideOf A K B C :=
  Elements.exists_onCircle_sameSideOf hB hC hK

/--
warning: `Elements.area_eq_zero_of_collinear` has been deprecated: Use `Elements.Tacit.area_eq_zero_of_collinear` instead

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.area_eq_zero_of_collinear` to `Tacit.area_eq_zero_of_collinear x`).

Hint: Replace the deprecated name:
  E̵l̵e̵m̵e̵n̵t̵s̵.̵a̵r̵e̵a̵_̵e̵q̵_̵z̵e̵r̵o̵_̵o̵f̵_̵c̵o̵l̵l̵i̵n̵e̵a̵r̵T̲a̲c̲i̲t̲.̲a̲r̲e̲a̲_̲e̲q̲_̲z̲e̲r̲o̲_̲o̲f̲_̲c̲o̲l̲l̲i̲n̲e̲a̲r̲
-/
#guard_msgs in
example {A B C : Point} (h : Collinear A B C) : △ A B C = 0 :=
  Elements.area_eq_zero_of_collinear h

end Audit
