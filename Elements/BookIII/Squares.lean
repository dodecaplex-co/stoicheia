import Elements.Figure.Basics
import Elements.BookII.Rectangles
import Elements.BookI.Squares
import Elements.BookI.Prop12
import Elements.BookI.Prop17
import Elements.BookI.Prop19
import Elements.BookI.Prop07
import Elements.BookI.Prop13
import Elements.BookI.HelpersRules

/-!
# Book III: squares on straight lines and the perpendicular from the centre

Book III borrows Book II's squares twice to compare straight lines, and passes from
equal squares to equal sides without a word: "therefore the square on FE which remains
is equal to the square on EG, therefore EF is equal to EG" (III.14); "the square on DE
is equal to the square on DB; therefore DE is equal to DB" (III.37). Book I proves it of
squares that are drawn (`Prop46.side_eq`), and says it once of the squares on straight
lines, with the fact that the square on a straight line is something, where I.48 first
needs it (`BookI.Prop46.sq`, `sq_pos`, in `Elements/BookI/Squares.lean`, which this file
imports).

The propositions that compare those squares (III.14, III.35, III.36) draw a
perpendicular from the centre to a straight line in the circle, and read off the figure
that it falls within the straight line, between its ends, before III.3 bisects it there.
That is said once too (`foot_between`), after III.2, in `Elements/BookIII/Feet.lean`.

Last come two facts about perpendiculars that Euclid reads off his figures in III.9, III.10,
III.15, III.16 and III.17: a straight line at right angles to another is at right angles to
it on both sides of the foot (`right_of_onLine`), and from one point two straight lines are
not at right angles to one straight line (`not_two_perpendiculars`).

Each docstring ends with the propositions the step cites; the certificate walks through
it and records them.
-/

namespace Elements

open Tacit BookI



/-- **A straight line at right angles to another is at right angles to it both ways.** If BK
makes a right angle with KC, it makes a right angle with KX for every other point X of the
straight line KC: on C's side of K the angle is the same angle, and on the other side it is
the adjacent angle, right too (I.13, `adjacent_eq_of_right`). Euclid reads this off the
figure wherever a perpendicular meets a straight line produced. [I. 13] -/
theorem right_of_onLine {B K C X : Point} {N : Line} (hK : OnLine K N) (hC : OnLine C N)
    (hX : OnLine X N) (hKC : K ≠ C) (hXK : X ≠ K) (hB : ¬ OnLine B N) (hBKC : ∠ B K C = ∟) :
    ∠ B K X = ∟ := by
  have hBK : B ≠ K := fun e => hB (e ▸ hK)
  by_cases hb : Between X K C
  · have h := adjacent_eq_of_right hC hX (between_symm hb) hB
      (by rw [angle_symm hKC.symm hBK]; exact hBKC)
    rw [← h, angle_symm hKC.symm hBK]; exact hBKC
  · rw [angle_onRay_right ⟨hKC, hXK, ⟨N, hK, hC, hX⟩, hb⟩ hBK]; exact hBKC

/-- **From one point, two straight lines are not at right angles to one straight line.** Were
BE and BF both at right angles to EF, the triangle BEF would have two right angles, and two
angles of a triangle are less than two right angles. [I. 17] -/
theorem not_two_perpendiculars {B E F : Point} {L : Line} (hE : OnLine E L) (hF : OnLine F L)
    (hEF : E ≠ F) (hB : ¬ OnLine B L) (hBEF : ∠ B E F = ∟) (hBFE : ∠ B F E = ∟) : False := by
  have h17 := (Prop17 (Triangle.of_line hE hF hEF hB).cab).1
  rw [hBEF, angle_symm hEF (fun e : B = F => hB (e ▸ hF)), hBFE] at h17
  exact lt_irrefl _ h17

end Elements
