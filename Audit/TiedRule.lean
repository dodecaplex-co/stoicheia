import Elements.BookI.Prop04
import Elements.BookI.Prop08

/-!
# Superposition: the rule is exactly as strong as I.4 and I.8 together

The rule of superposition, `Tacit.superposition`, is stated as an elimination rule: given a
triangle ABC, and a triangle on a straight line L with DE equal to AB, FD equal to CA and
either the angle at D equal to the angle at A (I.4's case) or EF equal to BC (I.8's case),
a proof of an equality of two magnitudes may suppose the triangle ABC laid down on DE, on
F's side of L, its sides, its angles and its area kept.

Over the other axioms, the rule and the two propositions it serves, I.4 (two sides and the
angle between them) and I.8 (three sides), each give the other.

* From the rule to I.4 and I.8: `BookI.Prop4` and `BookI.Prop8` are proved with it.
  `Audit/Superposition.lean` pins their complete axiom lists, the rule among them.
* From I.4 and I.8 to the rule: `superposition_of_I4_I8` below takes I.4 and I.8 as
  hypotheses, their statements word for word, and proves the rule's statement from them
  with Same side 1 (`same_side_refl`, proved in Book Zero), Metric 3 and 4 (`len_symm`,
  `angle_symm`) and facts of Book Zero. Its pin below shows no `Tacit.superposition`. The
  example after it checks that the hypotheses are I.4's and I.8's statements and the
  conclusion is the rule's statement: Lean accepts the theorem at those three types.

So the rule assumes no more than I.4 and I.8 together, and no less. Neither proposition
says "there is", so nothing that follows from them alone gives a point: the rule constructs
nothing, even by contradiction.

At each renewal, read the whole list and check that `sorryAx` is absent.
-/

set_option warningAsError true

namespace Audit

open Elements Elements.Tacit

/-- The rule of superposition, from I.4 and I.8 taken as hypotheses. The angle at A is the
angle at D: given, in I.4's case, or by I.8, in I.8's. Then I.4 gives the triangle DEF the
base, the area and the other angles of ABC, so F itself is where C falls, and the rule's
premise applies to it. -/
theorem superposition_of_I4_I8
    (I4 : ∀ {A B C D E F : Point}, Triangle A B C → Triangle D E F → ‖A B‖ = ‖D E‖ →
      ‖A C‖ = ‖D F‖ → ∠ B A C = ∠ E D F →
      ‖B C‖ = ‖E F‖ ∧ △ A B C = △ D E F ∧ ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E)
    (I8 : ∀ {A B C D E F : Point}, Triangle A B C → Triangle D E F → ‖A B‖ = ‖D E‖ →
      ‖A C‖ = ‖D F‖ → ‖B C‖ = ‖E F‖ → ∠ B A C = ∠ E D F)
    {A B C D E F : Point} {L : Line} {k : Kind} {a b : Magnitude k}
    (hABC : Triangle A B C) (hD : OnLine D L) (hE : OnLine E L) (hF : ¬ OnLine F L)
    (hDE : ‖D E‖ = ‖A B‖) (hFD : ‖F D‖ = ‖C A‖)
    (htie : ∠ E D F = ∠ B A C ∨ ‖E F‖ = ‖B C‖)
    (h : ∀ F' : Point, SameSide F' F L → ‖E F'‖ = ‖B C‖ → ‖F' D‖ = ‖C A‖ →
      ∠ E D F' = ∠ B A C → ∠ D F' E = ∠ A C B → ∠ F' E D = ∠ C B A → △ A B C = △ D E F' →
      a = b) :
    a = b := by
  have hDEne : D ≠ E := ne_of_len_eq hDE hABC.ne₁₂
  have hDEF : Triangle D E F := Triangle.of_line hD hE hDEne hF
  have hAC : ‖A C‖ = ‖D F‖ := (len_symm A C).trans (hFD.symm.trans (len_symm F D))
  /- The angle at A is the angle at D: given (I.4's case), or by I.8. -/
  have hA : ∠ B A C = ∠ E D F := by
    rcases htie with h1 | h2
    · exact h1.symm
    · exact I8 hABC hDEF hDE.symm hAC h2.symm
  /- I.4: the triangle DEF has the base, the area and the other angles of ABC. -/
  obtain ⟨hBC, harea, hB, hC⟩ := I4 hABC hDEF hDE.symm hAC hA
  exact h F (same_side_refl hF) hBC.symm hFD hA.symm hC.symm
    ((angle_symm hDEF.ne₂₃.symm hDEne).trans
      (hB.symm.trans (angle_symm hABC.ne₁₂ hABC.ne₂₃.symm))) harea

/-- The hypotheses are the statements of I.4 and I.8 as the edition proves them, and the
conclusion is the rule's statement. -/
example (I4 : type_of% @BookI.Prop4) (I8 : type_of% @BookI.Prop8) :
    type_of% @Tacit.superposition :=
  @superposition_of_I4_I8 I4 I8

end Audit

/--
info: 'Audit.superposition_of_I4_I8' depends on axioms: [propext,
 Classical.choice,
 Elements.Definition15,
 Elements.Postulate1,
 Elements.Postulate2,
 Elements.Postulate3,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.angle_symm,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.circles_meet,
 Elements.Tacit.circles_meet_same_side,
 Elements.Tacit.exists_point,
 Elements.Tacit.exists_point_inside_circle,
 Elements.Tacit.exists_point_on_line,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.line_unique,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero,
 Elements.Tacit.not_on_line_of_same_side,
 Elements.Tacit.pasch2,
 Elements.Tacit.same_side_trans]
-/
#guard_msgs in
#print axioms Audit.superposition_of_I4_I8
