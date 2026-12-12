import Elements.Foundations.Tacit.Metric

/-!
# Tacit rules: from the figure to magnitudes, and back

Where B lies between A and C, the whole AC is equal to AB and BC together. The
words are ours: Euclid moves between the figure and its magnitudes all the time,
and never states the rule.
These are the transfer inferences of System E, §3.6 (Avigad, Dean and Mumma, 2009).
Diagram-angle rule 5 is Postulate 5 itself, and the forward half of diagram-segment rule 3
is Definition 15. One half of Diagram-angle rule 3 is Postulate 4; its other half and the
converse of Diagram-angle rule 2 are proved after I.13, in `Elements.BookI.HelpersRules`.

Intersections 5, `line_circle_beyond`, is proved at the end of this file, from Postulate 2,
the weaker rule `line_leaves_circle` and Intersections 4.

The following former assumptions are proved in Book Zero:
* `Elements.Figure.RuleBase`: `on_circle_of_len_eq`.
* `Elements.Figure.Incidence`: `inside_of_len_lt`, `len_lt_of_inside`.
* `Elements.Figure.AreaRules`: `between_of_area_add`.
-/

namespace Elements.Tacit

variable {A B C D : Point} {L M : Line} {α β : Circle}

/-! ## Segments -/

/-- If B is between A and C, then AB and BC together make up AC.
(Diagram-segment 1) -/
axiom len_add_of_between (h : Between A B C) : ‖A B‖ + ‖B C‖ = ‖A C‖

/-! ## Angles -/

/-- If the angle BAC is nothing, C lies on the ray from A through B.
(Diagram-angle 1) -/
axiom same_ray_of_angle_eq_zero (hAB : A ≠ B) (hAC : A ≠ C) (hA : OnLine A L)
    (hB : OnLine B L) (h : ∠ B A C = 0) : OnLine C L ∧ ¬ Between B A C

/-- If D lies within the angle BAC, then BAC is made up of BAD and DAC.
(Diagram-angle 2) -/
axiom angle_add_of_inside (hAL : OnLine A L) (hAM : OnLine A M) (hB : OnLine B L)
    (hC : OnLine C M) (hAB : A ≠ B) (hAC : A ≠ C) (hDL : ¬ OnLine D L) (hDM : ¬ OnLine D M)
    (hLM : L ≠ M) (hBD : SameSide B D M) (hCD : SameSide C D L) :
    ∠ B A C = ∠ B A D + ∠ D A C

/-- The angle doesn't change if its arms are traced through other points on the
same rays. (Diagram-angle 4) -/
axiom angle_eq_of_same_rays {B' C' : Point} (hAL : OnLine A L) (hB : OnLine B L)
    (hB' : OnLine B' L) (hAM : OnLine A M) (hC : OnLine C M) (hC' : OnLine C' M)
    (hBA : B ≠ A) (hB'A : B' ≠ A) (hCA : C ≠ A) (hC'A : C' ≠ A) (hBB' : ¬ Between B A B')
    (hCC' : ¬ Between C A C') : ∠ B A C = ∠ B' A C'

/-! ## Areas -/

/-- Three points on one straight line make no triangle: its area is nothing. (Metric 6 and
Diagram-area 1, as one rule) -/
axiom area_eq_zero_of_collinear (h : Collinear A B C) : △ A B C = 0

/-- A "triangle" whose corners lie on one straight line has no area. (Diagram-area 1, read
off `area_eq_zero_of_collinear`) -/
theorem area_eq_zero_of_on_line (hA : OnLine A L) (hB : OnLine B L) (_hAB : A ≠ B)
    (hC : OnLine C L) : △ A B C = 0 :=
  area_eq_zero_of_collinear ⟨L, hA, hB, hC⟩

/-- A triangle with no area has its corners on one straight line. (Diagram-area 1) -/
axiom on_line_of_area_eq_zero (hA : OnLine A L) (hB : OnLine B L) (hAB : A ≠ B)
    (h : △ A B C = 0) : OnLine C L

/-- Cutting a triangle in two from a vertex adds up. (Diagram-area 2) -/
axiom area_add_of_between (hA : OnLine A L) (hB : OnLine B L) (hC : OnLine C L)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) (hD : ¬ OnLine D L) (h : Between A C B) :
    △ A C D + △ D C B = △ A D B

end Elements.Tacit

/-! ## Intersections 5, proved

Postulate 2 produces the straight line from C through B beyond B; `line_leaves_circle` gives a
point D of it beyond B that is not within the circle; if D is not on the circle, Intersections 4
(`line_circle_between`) gives the crossing X between B and D; and the order step below, from
lengths and the three orders of three points on a line, puts B between X and C. The order step
is proved here from the rules alone, because Book Zero's order lemmas are proved after
Intersections 5, some of them with it. -/

namespace Elements.RuleProofs.Beyond

open Tacit

variable {L : Line}

/-- Magnitude addition is associative in this proof namespace. -/
local instance {k : Kind} : Std.Associative (α := Magnitude k) (· + ·) := ⟨add_assoc⟩
/-- Magnitude addition is commutative in this proof namespace. -/
local instance {k : Kind} : Std.Commutative (α := Magnitude k) (· + ·) := ⟨add_comm⟩

/-- Two different points are some distance apart (Metric 1). -/
theorem pos_of_ne {P Q : Point} (h : P ≠ Q) : 0 < ‖P Q‖ := by
  rcases lt_trichotomy 0 ‖P Q‖ with h1 | h1 | h1
  · exact h1
  · exact absurd ((len_eq_zero_iff P Q).1 h1.symm) h
  · exact absurd h1 (not_lt_zero _)

/-- A sum is not less than its second part. -/
theorem not_add_lt_right {k : Kind} (a b : Magnitude k) : ¬ a + b < b := by
  intro hlt
  rcases lt_trichotomy a 0 with h | h | h
  · exact not_lt_zero _ h
  · rw [h, add_comm, add_zero] at hlt; exact lt_irrefl _ hlt
  · have := CommonNotion5 (a := b) h
    rw [add_comm b a] at this
    exact lt_irrefl _ (lt_trans this hlt)

/-- The first and middle points of an order differ (Between 1). -/
theorem first_ne {P Q R : Point} (h : Between P Q R) : P ≠ Q := by
  intro e; subst e; exact not_between_of_between h h

/-- The two ends of an order differ: were they one point, the two parts would be nothing. -/
theorem ends_ne {P Q R : Point} (h : Between P Q R) : P ≠ R := by
  intro e; subst e
  have hs := len_add_of_between h
  rw [len_self] at hs
  have hQ : ‖Q P‖ = 0 := by
    rcases lt_trichotomy ‖Q P‖ 0 with h1 | h1 | h1
    · exact absurd h1 (not_lt_zero _)
    · exact h1
    · have := CommonNotion5 (a := ‖P Q‖) h1
      rw [hs] at this; exact absurd this (not_lt_zero _)
  exact first_ne h ((len_eq_zero_iff Q P).1 hQ).symm

/-- Three different points of one straight line: no one length exceeds the other two. -/
theorem collinear_le {P Q R : Point} (hP : OnLine P L) (hQ : OnLine Q L) (hR : OnLine R L)
    (hPQ : P ≠ Q) (hQR : Q ≠ R) (hPR : P ≠ R) : ¬ ‖P Q‖ + ‖Q R‖ < ‖P R‖ := by
  intro hlt
  rcases between_cases hPQ hQR hPR hP hQ hR with h | h | h
  · rw [len_add_of_between h] at hlt; exact lt_irrefl _ hlt
  · -- Q P R : QP + PR = QR, so PR < QR ≤ PQ + QR
    have e := len_add_of_between h
    have h1 : ‖P R‖ < ‖Q R‖ := by
      rw [← e, add_comm]; exact CommonNotion5 (pos_of_ne hPQ.symm)
    exact not_add_lt_right ‖P Q‖ ‖Q R‖ (lt_trans hlt h1)
  · -- P R Q : PR + RQ = PQ, so PR < PQ ≤ PQ + QR
    have e := len_add_of_between h
    have h1 : ‖P R‖ < ‖P Q‖ := by
      rw [← e]; exact CommonNotion5 (pos_of_ne hQR.symm)
    have h2 : ‖P Q‖ < ‖P Q‖ + ‖Q R‖ := CommonNotion5 (pos_of_ne hQR)
    exact lt_irrefl _ (lt_trans hlt (lt_trans h1 h2))

/-- The order step: if B is between C and D, and X between B and D, then B is between X and C. -/
theorem order_step {B C D X : Point} (hBL : OnLine B L) (hCL : OnLine C L) (hDL : OnLine D L)
    (hXL : OnLine X L) (hCBD : Between C B D) (hBXD : Between B X D) : Between X B C := by
  have hXB : X ≠ B := (first_ne hBXD).symm
  have hBC : B ≠ C := (first_ne hCBD).symm
  have hXC : X ≠ C := by
    intro e; subst e; exact not_between_of_between hCBD hBXD
  have hXD : X ≠ D := (first_ne (between_symm hBXD)).symm
  have hCD : C ≠ D := ends_ne hCBD
  have hCX := collinear_le hCL hXL hDL hXC.symm hXD hCD
  have e2 := len_add_of_between hCBD
  have e3 := len_add_of_between hBXD
  rcases between_cases hXB hBC hXC hXL hBL hCL with h | h | h
  · exact h
  · -- B X C
    have e1 := len_add_of_between h
    have hEq : ‖C D‖ = (‖C X‖ + ‖X D‖) + (‖B X‖ + ‖B X‖) := by
      rw [← e2, ← e3, len_symm C B, ← e1, len_symm C X]; ac_rfl
    have hpos : 0 < ‖B X‖ + ‖B X‖ :=
      lt_trans (pos_of_ne hXB.symm) (CommonNotion5 (pos_of_ne hXB.symm))
    have := CommonNotion5 (a := ‖C X‖ + ‖X D‖) hpos
    rw [← hEq] at this
    exact absurd this hCX
  · -- X C B
    have e1 := len_add_of_between h
    have hEq : ‖C D‖ = (‖C X‖ + ‖X D‖) + (‖C B‖ + ‖C B‖) := by
      rw [← e2, ← e3, len_symm B X, ← e1, len_symm X C]; ac_rfl
    have hpos : 0 < ‖C B‖ + ‖C B‖ :=
      lt_trans (pos_of_ne hBC.symm) (CommonNotion5 (pos_of_ne hBC.symm))
    have := CommonNotion5 (a := ‖C X‖ + ‖X D‖) hpos
    rw [← hEq] at this
    exact absurd this hCX

end Elements.RuleProofs.Beyond

namespace Elements.Tacit

/-- A straight line through a point B inside a circle, produced beyond B
away from C, cuts the circle there. (Intersections 5) Postulate 2 produces it beyond B;
`line_leaves_circle` takes it out of the circle; Intersections 4 gives the crossing. -/
theorem line_circle_beyond {B C : Point} {L : Line} {α : Circle}
    (hB : InsideCircle B α) (hBL : OnLine B L) (hCL : OnLine C L) (hCB : C ≠ B) :
    ∃ A : Point, OnCircle A α ∧ OnLine A L ∧ Between A B C := by
  obtain ⟨A, hAL, hCBA, -⟩ := Postulate2 hCL hBL hCB []
  obtain ⟨D, hDL, hCBD, hDin⟩ := line_leaves_circle hB hBL hCL hAL hCBA
  by_cases hDon : OnCircle D α
  · exact ⟨D, hDon, hDL, between_symm hCBD⟩
  · obtain ⟨X, hXα, hXL, hBXD⟩ := line_circle_between hB hBL ⟨hDin, hDon⟩ hDL
    exact ⟨X, hXα, hXL, RuleProofs.Beyond.order_step hBL hCL hDL hXL hCBD hBXD⟩

end Elements.Tacit
