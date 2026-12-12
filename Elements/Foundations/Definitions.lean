import Elements.Foundations.CommonNotions

/-!
# The Definitions of Book I

Most of Euclid's twenty-three definitions name things (a point, a line, a
surface, an angle, a figure). The ones that do real work in the proofs are
written out here. Of the others, `Words.lean` quotes Definition 1 on `Point`,
names Definitions 4 and 16 on `Line` and `Centre`, and says that 2 and 3 have no
Lean word; `Elements/Figure/Angles.lean` quotes 8 and 9, and `Figures.lean` and
`Phrases.lean` quote 14. No Lean file quotes 5–7, 13, 17 or 18.
Of these, 5–7 have no Lean word; 13 is represented for outlines by
`Figures.Outline.Boundary` in `Figures.lean` (I.45). Book I does not render
17's circle diameter or 18's semicircle. The
isosceles and right-angled triangles of Definitions 20 and 21 have no Lean word:
no statement or proof needs one, for I.5 and I.6 speak of the two equal sides
directly, and I.47 says that the angle BAC is right.

Definition 15 is special: it is a definition that carries content ("all the
straight lines falling upon it from one point ... are equal"), so it is an
`axiom`, and it shows up in `#print axioms` wherever a proof uses it. That
every circle has such a point, its centre (Definition 16), is a tacit rule of
our own, `exists_centre`, in `Tacit/Constructions.lean`.
-/

namespace Elements

/-- **Definition 10.** "When a straight line set up on a straight line makes the
adjacent angles equal to one another, each of the equal angles is right…"

The angle `ABC` is right when, continuing `AB` beyond `B` to some `D`, the
straight line `BC` makes the adjacent angles `ABC` and `CBD` equal. The clause
`¬ Collinear A B C` rules out a degenerate `C`, such as `C` at `B`, where both
angles would be nothing and Postulate 4 would be false. -/
def IsRightAngle (A B C : Point) : Prop :=
  ∃ D : Point, Between A B D ∧ ¬ Collinear A B C ∧ ∠ A B C = ∠ C B D

/-- **Definition 11.** "An obtuse angle is an angle greater than a right angle." -/
def IsObtuse (A B C : Point) : Prop := ∟ < ∠ A B C

/-- **Definition 12.** "An acute angle is an angle less than a right angle." -/
def IsAcute (A B C : Point) : Prop := ∠ A B C < ∟

/-- **Definition 15.** "A circle is a plane figure contained by one line such
that all the straight lines falling upon it from one point among those lying
within the figure are equal to one another."

So any two radii of a circle are equal. -/
axiom Definition15 {A B C : Point} {α : Circle} (hA : Centre A α) (hB : OnCircle B α)
    (hC : OnCircle C α) : ‖A B‖ = ‖A C‖

/-- **Definition 19.** A trilateral figure: three points not on one straight
line, joined by three straight lines. -/
def Triangle (A B C : Point) : Prop := ¬ Collinear A B C

/-- **Definition 20.** "Of trilateral figures, an equilateral triangle is that
which has its three sides equal…" -/
def Equilateral (A B C : Point) : Prop :=
  Triangle A B C ∧ ‖A B‖ = ‖B C‖ ∧ ‖B C‖ = ‖C A‖

/-- **Definition 22.** "Of quadrilateral figures, a square is that which is both
equilateral and right-angled…" The corners A, B, C, D, in order, form a figure:
the straight line of each side has the other two corners on one side of it.
The four sides are equal and the four angles right. -/
def Square (A B C D : Point) : Prop :=
  ‖A B‖ = ‖B C‖ ∧ ‖B C‖ = ‖C D‖ ∧ ‖C D‖ = ‖D A‖ ∧
    ∠ D A B = ∟ ∧ ∠ A B C = ∟ ∧ ∠ B C D = ∟ ∧ ∠ C D A = ∟ ∧
    (A ≠ B ∧ ∀ L : Line, OnLine A L → OnLine B L → SameSide C D L) ∧
    (B ≠ C ∧ ∀ L : Line, OnLine B L → OnLine C L → SameSide D A L) ∧
    (C ≠ D ∧ ∀ L : Line, OnLine C L → OnLine D L → SameSide A B L) ∧
    (D ≠ A ∧ ∀ L : Line, OnLine D L → OnLine A L → SameSide B C L)

/-- **Definition 23.** "Parallel straight lines are straight lines which, being in
the same plane and being produced indefinitely in both directions, do not meet
one another in either direction." -/
def Parallel (L M : Line) : Prop :=
  L ≠ M ∧ ¬ ∃ P : Point, OnLine P L ∧ OnLine P M

end Elements
