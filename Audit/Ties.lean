import Elements.Figure.Sides
import Elements.Figure.Parallelograms

/-!
# Avoid lists and the square as a figure

Postulate 2's finite avoid list follows from its empty-list case; so do the lists of
`exists_point` and `exists_point_on_line`, given two points (of the straight line), and the
pins at the end show that neither rule is used. `exists_point_inside_circle_avoid` ties
`exists_point_inside_circle`'s list to its plain form for a circle with distinct radius endpoints.

`folded_square` proves that Definition I.22 refuses a square folded onto its base:
`Square.iff_figure` requires its far corners to lie together on one side of the base,
so they cannot lie on the base itself.
-/

set_option warningAsError true

namespace Audit

open Elements Elements.Tacit

/- These order proofs take their line incidences explicitly. The general Book Zero
versions recover incidence using side symmetry, whose proof uses nonempty avoid lists. -/

private theorem between_left_plain {A B C D : Point} {L : Line}
    (hAL : OnLine A L) (hBL : OnLine B L) (hCL : OnLine C L) (hDL : OnLine D L)
    (h₁ : Between A B C) (h₂ : Between A D B) : Between A D C := by
  have hDC : D ≠ C := by
    rintro rfl
    exact RuleProofs.Order.not_between_lengths (between_symm h₁) (between_symm h₂)
  rcases between_cases (ne_of_between h₂) hDC (ne_of_between_ends h₁)
      hAL hDL hCL with h | h | h
  · exact h
  · have hsum : ‖D B‖ + ‖B C‖ < ‖A C‖ := by
      rw [← len_add_of_between h₁, ← len_add_of_between h₂, add_assoc,
        add_comm ‖A D‖]
      exact CommonNotion5 (RuleProofs.Beyond.pos_of_ne (ne_of_between h₂))
    exact False.elim (RuleProofs.Order.collinear_triangle hDL hBL hCL
      (ne_of_between (between_symm h₂)).symm
      (ne_of_between (between_symm h₁)).symm hDC
      (lt_trans hsum (RuleProofs.Order.len_lt_right h)))
  · exact False.elim (lt_irrefl _
      (lt_trans (RuleProofs.Order.len_lt_left h₂)
        (lt_trans (RuleProofs.Order.len_lt_left h₁) (RuleProofs.Order.len_lt_left h))))

private theorem not_between_three_plain {A B C D : Point} {L : Line}
    (hA : OnLine A L) (hC : OnLine C L) (hD : OnLine D L)
    (hABC : Between A B C) (hABD : Between A B D) : ¬ Between C B D := by
  intro hCBD
  rcases between_cases (ne_of_between_ends hABC) (ne_of_between_ends hCBD)
      (ne_of_between_ends hABD) hA hC hD with hACD | hCAD | hADC
  · exact RuleProofs.Order.spoke_order_impossible hABC hABD hCBD hACD
  · exact RuleProofs.Order.spoke_order_impossible (between_symm hABC) hCBD hABD hCAD
  · exact RuleProofs.Order.spoke_order_impossible hABD hABC (between_symm hCBD) hADC

private theorem between_right_plain {A B C D : Point} {L : Line}
    (hAL : OnLine A L) (hBL : OnLine B L) (hCL : OnLine C L) (hDL : OnLine D L)
    (h₁ : Between A B C) (h₂ : Between B C D) : Between A B D := by
  have hAD : A ≠ D := by
    rintro rfl
    exact RuleProofs.Order.not_between_lengths (between_symm h₁) h₂
  rcases between_cases (ne_of_between h₁) (ne_of_between_ends h₂) hAD
      hAL hBL hDL with hABD | hBAD | hADB
  · exact hABD
  · have hADC : Between A D C := by
      rcases between_cases (ne_of_between_ends h₁)
          (ne_of_between (between_symm h₂)).symm hAD hAL hCL hDL
          with hACD | hCAD | hADC
      · exact False.elim (RuleProofs.Order.not_between_lengths hBAD
          (between_left_plain hAL hCL hDL hBL hACD h₁))
      · exact False.elim (RuleProofs.Order.not_between_lengths h₂
          (between_left_plain hCL hAL hDL hBL hCAD (between_symm h₁)))
      · exact hADC
    obtain ⟨E, hEL, hBDE, -⟩ := Postulate2 hBL hDL (ne_of_between_ends h₂) []
    have hADE : Between A D E :=
      RuleProofs.Beyond.order_step hDL hEL hBL hAL (between_symm hBDE) (between_symm hBAD)
    have hCDE : Between C D E :=
      RuleProofs.Beyond.order_step hDL hEL hBL hCL (between_symm hBDE) (between_symm h₂)
    exact False.elim (not_between_three_plain hCL hAL hEL (between_symm hADC) hCDE hADE)
  · exact False.elim (RuleProofs.Order.not_between_lengths (between_symm h₁)
      (between_left_plain hBL hDL hAL hCL (between_symm hADB) h₂))

/-- A finite avoid list for production, using only empty-list production. After avoiding
its tail, keep the point if it differs from the head; otherwise produce again and avoid
the tail beyond that point. Strict betweenness excludes the head. -/
theorem postulate2_avoid {B C : Point} {L : Line} (hB : OnLine B L) (hC : OnLine C L)
    (hBC : B ≠ C) (avoid : List Point) :
    ∃ A : Point, OnLine A L ∧ Between B C A ∧ A ∉ avoid := by
  induction avoid generalizing B C with
  | nil => exact Postulate2 hB hC hBC []
  | cons P ps ih =>
    obtain ⟨A, hA, hBCA, hAps⟩ := ih hB hC hBC
    by_cases hAP : A = P
    · obtain ⟨D, hD, hCAD, hDps⟩ :=
        ih hC hA (ne_of_between (between_symm hBCA)).symm
      refine ⟨D, hD, between_right_plain hB hC hA hD hBCA hCAD, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => (ne_of_between (between_symm hCAD)) (e.trans hAP.symm), hDps⟩
    · exact ⟨A, hA, hBCA, by simpa only [List.mem_cons, not_or] using And.intro hAP hAps⟩

/-- `exists_point_on_line` with its finite avoid list, for a straight line given by two of its
points, as Postulate 1 gives every straight line Euclid draws: Postulate 2's empty-list case
(`postulate2_avoid`) finds, beyond the second point, one the list avoids. The pin below shows
that neither point rule is used. -/
theorem exists_point_on_line_avoid {A B : Point} {L : Line} (hA : OnLine A L) (hB : OnLine B L)
    (hAB : A ≠ B) (avoid : List Point) : ∃ P : Point, OnLine P L ∧ P ∉ avoid := by
  obtain ⟨P, hP, -, hPa⟩ := postulate2_avoid hA hB hAB avoid
  exact ⟨P, hP, hPa⟩

/-- `exists_point` with its finite avoid list, given two points: Postulate 1 joins them, and
the straight line holds a point the list avoids (`exists_point_on_line_avoid`). -/
theorem exists_point_avoid {A B : Point} (hAB : A ≠ B) (avoid : List Point) :
    ∃ P : Point, P ∉ avoid := by
  obtain ⟨L, hA, hB⟩ := Postulate1 A B hAB
  obtain ⟨P, -, hPa⟩ := exists_point_on_line_avoid hA hB hAB avoid
  exact ⟨P, hPa⟩

/-- Every centre is inside its circle, from the plain form alone (no avoid list). -/
private theorem centre_inside_plain (plain : ∀ β : Circle, ∃ O : Point, InsideCircle O β)
    {A : Point} {α : Circle} (hA : Centre A α) : InsideCircle A α := by
  obtain ⟨O, hO⟩ := plain α
  by_cases hAO : A = O
  · exact hAO ▸ hO
  apply Classical.byContradiction
  intro hnot
  obtain ⟨L, hAL, hOL⟩ := Postulate1 A O hAO
  obtain ⟨P, hP, _, hPOA⟩ := line_circle_beyond hO hOL hAL hAO
  have hnoton : ¬ OnCircle A α := by
    intro hon
    have h0 : ‖A P‖ = 0 := (Definition15 hA hP hon).trans (len_self A)
    exact RuleProofs.Beyond.ends_ne hPOA ((len_eq_zero_iff A P).1 h0).symm
  obtain ⟨Q, hQ, _, hOQA⟩ := line_circle_between hO hOL ⟨hnot, hnoton⟩ hAL
  have h₁ := CommonNotion5 (a := ‖O A‖)
    (RuleProofs.Beyond.pos_of_ne (RuleProofs.Beyond.first_ne hPOA))
  rw [add_comm ‖O A‖ ‖P O‖, len_add_of_between hPOA] at h₁
  have h₂ := CommonNotion5 (a := ‖Q A‖)
    (RuleProofs.Beyond.pos_of_ne (RuleProofs.Beyond.first_ne hOQA))
  rw [add_comm ‖Q A‖ ‖O Q‖, len_add_of_between hOQA] at h₂
  have heq : ‖Q A‖ = ‖P A‖ :=
    (len_symm Q A).trans ((Definition15 hA hQ hP).trans (len_symm A P))
  have hlt := lt_trans h₂ h₁
  rw [heq] at hlt
  exact lt_irrefl _ hlt

/-- A point between the centre and a point of the circle is inside it, from the plain form. -/
private theorem inside_of_between_centre_plain (plain : ∀ β : Circle, ∃ O : Point, InsideCircle O β)
    {A B X : Point} {α : Circle} (hA : Centre A α) (hB : OnCircle B α) (hAXB : Between A X B) :
    InsideCircle X α := by
  have hAin := centre_inside_plain plain hA
  have hlt : ‖A X‖ < ‖A B‖ := by
    have := CommonNotion5 (a := ‖A X‖)
      (RuleProofs.Beyond.pos_of_ne (RuleProofs.Beyond.first_ne (between_symm hAXB)).symm)
    rwa [len_add_of_between hAXB] at this
  apply Classical.byContradiction
  intro hnot
  by_cases hon : OnCircle X α
  · rw [Definition15 hA hon hB] at hlt
    exact lt_irrefl _ hlt
  · have hAX : A ≠ X := RuleProofs.Beyond.first_ne hAXB
    obtain ⟨L, hAL, hXL⟩ := Postulate1 A X hAX
    obtain ⟨P, hP, _, hAPX⟩ := line_circle_between hAin hAL ⟨hnot, hon⟩ hXL
    have h₁ : ‖A P‖ < ‖A X‖ := by
      have := CommonNotion5 (a := ‖A P‖)
        (RuleProofs.Beyond.pos_of_ne (RuleProofs.Beyond.first_ne (between_symm hAPX)).symm)
      rwa [len_add_of_between hAPX] at this
    rw [Definition15 hA hP hB] at h₁
    exact lt_irrefl _ (lt_trans h₁ hlt)

/- Side symmetry needs two points of its line. Here they are supplied explicitly,
so the circle construction uses the plain interior hypothesis and no point-list rule. -/
private theorem same_side_symm_plain (plain : ∀ β : Circle, ∃ O : Point, InsideCircle O β)
    {O P A B : Point} {L : Line} (hOL : OnLine O L) (hPL : OnLine P L)
    (hOP : O ≠ P) (h : SameSide A B L) : SameSide B A L := by
  have hA := not_on_line_of_same_side h
  obtain ⟨α, hOα, hPα⟩ := Postulate3 O P hOP
  obtain ⟨β, hPβ, hOβ⟩ := Postulate3 P O hOP.symm
  have hm := circles_meet hPα (centre_inside_plain plain hOα)
    (centre_inside_plain plain hPβ) hOβ
  obtain ⟨X, _, _, hXA⟩ := circles_meet_same_side hm hOα hPβ hOL hPL hA
  exact same_side_trans h (same_side_trans hXA hXA)

/- The three rays provide the distinct points needed for each use of side symmetry. -/
private theorem triple_incidence1_plain
    (plain : ∀ β : Circle, ∃ O : Point, InsideCircle O β)
    {A B C D : Point} {L M N : Line}
    (hAL : OnLine A L) (hAM : OnLine A M) (hAN : OnLine A N)
    (hB : OnLine B L) (hC : OnLine C M) (hD : OnLine D N) (hCD : SameSide C D L)
    (hBC : SameSide B C N) : ¬ SameSide B D M := by
  intro hBD
  have hCL := not_on_line_of_same_side hCD
  have hBN := not_on_line_of_same_side hBC
  have hAB : A ≠ B := fun e => hBN (e ▸ hAN)
  have hAC : A ≠ C := fun e => hCL (e ▸ hAL)
  have hDC := same_side_symm_plain plain hAL hB hAB hCD
  have hDL := not_on_line_of_same_side hDC
  have hAD : A ≠ D := fun e => hDL (e ▸ hAL)
  have hCN := not_on_line_of_same_side (same_side_symm_plain plain hAN hD hAD hBC)
  have hDM := not_on_line_of_same_side (same_side_symm_plain plain hAM hC hAC hBD)
  have hLN : L ≠ N := fun e => hBN (e ▸ hB)
  have hLM : L ≠ M := fun e => hCL (e ▸ hC)
  have e₁ := angle_add_of_inside hAL hAN hB hD hAB hAD hCL hCN hLN hBC hDC
  have e₂ := angle_add_of_inside hAL hAM hB hC hAB hAC hDL hDM hLM hBD hCD
  have hp₁ : 0 < ∠ C A D := RuleProofs.Elementary.positive
    (fun hz => hDM (same_ray_of_angle_eq_zero hAC hAD hAM hC hz).1)
  have hp₂ : 0 < ∠ D A C := RuleProofs.Elementary.positive
    (fun hz => hCN (same_ray_of_angle_eq_zero hAD hAC hAN hD hz).1)
  have hlt₁ := CommonNotion5 (a := ∠ B A C) hp₁
  have hlt₂ := CommonNotion5 (a := ∠ B A D) hp₂
  rw [← e₁] at hlt₁
  rw [← e₂] at hlt₂
  exact lt_irrefl _ (lt_trans hlt₁ hlt₂)

/- Pasch 3, choosing its extra point by the already tied line rule. -/
private theorem pasch3_plain (plain : ∀ β : Circle, ∃ O : Point, InsideCircle O β)
    {O P A B C : Point} {L : Line} (hOL : OnLine O L) (hPL : OnLine P L)
    (hOP : O ≠ P) (h : Between A B C) (hB : OnLine B L) : ¬ SameSide A C L := by
  intro hAC
  have hAL := not_on_line_of_same_side hAC
  have hCL := not_on_line_of_same_side (same_side_symm_plain plain hOL hPL hOP hAC)
  obtain ⟨Y, hYL, hY⟩ := exists_point_on_line_avoid hOL hPL hOP [B]
  have hYB : Y ≠ B := fun e => hY (e ▸ List.mem_singleton_self B)
  have hYA : Y ≠ A := fun e => hAL (e ▸ hYL)
  have hYC : Y ≠ C := fun e => hCL (e ▸ hYL)
  obtain ⟨M, hYM, hAM⟩ := Postulate1 Y A hYA
  obtain ⟨N, hYN, hCN⟩ := Postulate1 Y C hYC
  have hBM : ¬ OnLine B M := by
    intro hBM
    exact hAL (line_unique hYB hYM hBM hYL hB ▸ hAM)
  have hBN : ¬ OnLine B N := by
    intro hBN
    exact hCL (line_unique hYB hYN hBN hYL hB ▸ hCN)
  exact triple_incidence1_plain plain hYM hYL hYN hAM hB hCN
    (pasch2 h hAM hBM)
    (same_side_symm_plain plain hYN hCN hYC (pasch2 (between_symm h) hCN hBN)) hAC

/- I.1's two circles supply a point off AB. Their common point has both distances
equal to AB, which excludes all three possible collinear orders. -/
private theorem exists_off_line_plain (plain : ∀ β : Circle, ∃ O : Point, InsideCircle O β)
    {A B : Point} {L : Line} (hAL : OnLine A L) (hBL : OnLine B L) (hAB : A ≠ B) :
    ∃ C : Point, ¬ OnLine C L := by
  obtain ⟨α, hAα, hBα⟩ := Postulate3 A B hAB
  obtain ⟨β, hBβ, hAβ⟩ := Postulate3 B A hAB.symm
  obtain ⟨C, -, -, hCα, hCβ, -, -⟩ :=
    circles_meet hBα (centre_inside_plain plain hAα) (centre_inside_plain plain hBβ) hAβ
  have h₁ : ‖A C‖ = ‖A B‖ := Definition15 hAα hCα hBα
  have h₂ : ‖B C‖ = ‖B A‖ := Definition15 hBβ hCβ hAβ
  have hAC : A ≠ C := by
    intro e
    rw [← e, len_self] at h₁
    exact hAB ((len_eq_zero_iff A B).1 h₁.symm)
  have hBC : B ≠ C := by
    intro e
    rw [← e, len_self] at h₂
    exact hAB.symm ((len_eq_zero_iff B A).1 h₂.symm)
  refine ⟨C, fun hCL => ?_⟩
  rcases between_cases hAB hBC hAC hAL hBL hCL with h | h | h
  · have hlt := RuleProofs.Order.len_lt_left h
    rw [h₁] at hlt
    exact lt_irrefl _ hlt
  · have hlt := RuleProofs.Order.len_lt_left h
    rw [h₂] at hlt
    exact lt_irrefl _ hlt
  · have hlt := RuleProofs.Order.len_lt_left h
    rw [h₁] at hlt
    exact lt_irrefl _ hlt

/- Extend BC to D and AD to E. Relative to CE, D and A are on the same side,
whereas D and B are separated at C. Thus CE crosses AB strictly between its ends. -/
private theorem exists_between_plain (plain : ∀ β : Circle, ∃ O : Point, InsideCircle O β)
    {A B : Point} {L : Line} (hAL : OnLine A L) (hBL : OnLine B L) (hAB : A ≠ B) :
    ∃ X : Point, OnLine X L ∧ Between A X B := by
  obtain ⟨C, hCL⟩ := exists_off_line_plain plain hAL hBL hAB
  have hBC : B ≠ C := fun e => hCL (e ▸ hBL)
  obtain ⟨M, hBM, hCM⟩ := Postulate1 B C hBC
  have hAM : ¬ OnLine A M := fun hAM =>
    hCL (line_unique hAB hAM hBM hAL hBL ▸ hCM)
  obtain ⟨D, hDM, hBCD, -⟩ := postulate2_avoid hBM hCM hBC []
  have hDL : ¬ OnLine D L := fun hDL =>
    hCL (line_unique (ne_of_between_ends hBCD) hBM hDM hBL hDL ▸ hCM)
  have hAD : A ≠ D := fun e => hDL (e ▸ hAL)
  obtain ⟨N, hAN, hDN⟩ := Postulate1 A D hAD
  obtain ⟨E, hEN, hADE, -⟩ := postulate2_avoid hAN hDN hAD []
  have hDE : D ≠ E := (ne_of_between (between_symm hADE)).symm
  have hEM : ¬ OnLine E M := fun hEM =>
    hAM (line_unique hDE hDN hEN hDM hEM ▸ hAN)
  have hCE : C ≠ E := fun e => hEM (e ▸ hCM)
  obtain ⟨K, hCK, hEK⟩ := Postulate1 C E hCE
  have hDK : ¬ OnLine D K := fun hDK =>
    hEM (line_unique (ne_of_between (between_symm hBCD)) hDM hCM hDK hCK ▸ hEK)
  have hAK : ¬ OnLine A K := fun hAK =>
    hDK (line_unique (ne_of_between_ends hADE) hAN hEN hAK hEK ▸ hDN)
  have hBK : ¬ OnLine B K := fun hBK =>
    hDK (line_unique hBC hBM hCM hBK hCK ▸ hDM)
  have hDA : SameSide D A K := pasch2 (between_symm hADE) hEK hDK
  have hnot : ¬ SameSide A B K := by
    intro hABK
    exact pasch3_plain plain hCK hEK hCE (between_symm hBCD) hCK
      (same_side_trans (same_side_symm_plain plain hCK hEK hCE hDA) hABK)
  obtain ⟨-, X, hXK, hXL⟩ := lines_meet_of_opposite_sides ⟨hAK, hBK, hnot⟩ hAL hBL
  have hAX : A ≠ X := fun e => hAK (e ▸ hXK)
  have hBX : B ≠ X := fun e => hBK (e ▸ hXK)
  refine ⟨X, hXL, ?_⟩
  rcases between_cases hAX hBX.symm hAB hAL hXL hBL with h | h | h
  · exact h
  · exact False.elim (hnot (pasch2 h hXK hAK))
  · exact False.elim (hnot
      (same_side_symm_plain plain hCK hEK hCE (pasch2 (between_symm h) hXK hBK)))

/- Shrinking towards A excludes the head while preserving avoidance of the tail. -/
private theorem exists_between_avoid_plain
    (plain : ∀ β : Circle, ∃ O : Point, InsideCircle O β)
    {A B : Point} {L : Line} (hAL : OnLine A L) (hBL : OnLine B L)
    (hAB : A ≠ B) (avoid : List Point) :
    ∃ X : Point, OnLine X L ∧ Between A X B ∧ X ∉ avoid := by
  induction avoid generalizing A B with
  | nil =>
      obtain ⟨X, hXL, hAXB⟩ := exists_between_plain plain hAL hBL hAB
      exact ⟨X, hXL, hAXB, by simp⟩
  | cons P ps ih =>
      obtain ⟨X, hXL, hAXB, hXps⟩ := ih hAL hBL hAB
      by_cases hXP : X = P
      · obtain ⟨Y, hYL, hAYX, hYps⟩ := ih hAL hXL (ne_of_between hAXB)
        have hYP : Y ≠ P := hXP ▸ (ne_of_between (between_symm hAYX)).symm
        refine ⟨Y, hYL, between_left_plain hAL hXL hBL hYL hAXB hAYX, ?_⟩
        simpa only [List.mem_cons, not_or] using And.intro hYP hYps
      · exact ⟨X, hXL, hAXB, by
          simpa only [List.mem_cons, not_or] using And.intro hXP hXps⟩

/-- Points 8's finite avoid list follows from its plain form: a point between the
given centre and circumference point can avoid the list and is inside the circle. -/
theorem exists_point_inside_circle_avoid
    (plain : ∀ β : Circle, ∃ O : Point, InsideCircle O β)
    {A B : Point} {α : Circle} (hA : Centre A α) (hB : OnCircle B α) (hAB : A ≠ B)
    (avoid : List Point) : ∃ P : Point, InsideCircle P α ∧ P ∉ avoid := by
  obtain ⟨L, hAL, hBL⟩ := Postulate1 A B hAB
  obtain ⟨P, -, hAPB, hP⟩ := exists_between_avoid_plain plain hAL hBL hAB avoid
  exact ⟨P, inside_of_between_centre_plain plain hA hB hAPB, hP⟩

/-- Definition I.22 refuses a folded square: its far corners lie on the base,
whereas the figure clauses require them to lie on one side of it. -/
theorem folded_square {A B : Point} (hAB : A ≠ B) : ¬ Square A B A B := by
  intro h
  have hs : SameSideOf A B A B := (Square.iff_figure.mp h).2.1
  obtain ⟨L, hAL, hBL⟩ := Postulate1 A B hAB
  exact not_on_line_of_same_side (hs.sameSide hAL hBL) hAL

/-- The plain point form holds on a singleton, but its avoid-list form fails
(Lean: Audit/Ties.lean:352; Elements/Foundations/Tacit/Constructions.lean:35).
The remaining axioms' singleton interpretation is checked in
tests/r771-audit-test.lean (Lean: tests/r771-audit-test.lean:81). -/
theorem exists_point_plain_counterexample :
    (∃ _ : Unit, True) ∧ ¬ (∀ avoid : List Unit, ∃ P : Unit, P ∉ avoid) := by
  refine ⟨⟨(), True.intro⟩, ?_⟩
  intro h
  obtain ⟨P, hP⟩ := h [()]
  cases P
  exact hP (List.mem_singleton_self ())

/-- With every point on every line, the plain line form holds on a singleton,
but its avoid-list form fails (Lean: Audit/Ties.lean:362; Elements/Foundations/Tacit/Constructions.lean:38). -/
theorem exists_point_on_line_plain_counterexample :
    (∀ _ : Unit, ∃ _ : Unit, True) ∧
      ¬ (∀ (_ : Unit) (avoid : List Unit), ∃ P : Unit, True ∧ P ∉ avoid) := by
  refine ⟨fun _ => ⟨(), True.intro⟩, ?_⟩
  intro h
  obtain ⟨P, -, hP⟩ := h () [()]
  cases P
  exact hP (List.mem_singleton_self ())

/-- With every point inside every circle, the plain interior form holds on a
singleton, but its avoid-list form fails (Lean: Audit/Ties.lean:373; Elements/Foundations/Tacit/Constructions.lean:42). -/
theorem exists_point_inside_circle_plain_counterexample :
    (∀ _ : Unit, ∃ _ : Unit, True) ∧
      ¬ (∀ (_ : Unit) (avoid : List Unit), ∃ P : Unit, True ∧ P ∉ avoid) := by
  refine ⟨fun _ => ⟨(), True.intro⟩, ?_⟩
  intro h
  obtain ⟨P, -, hP⟩ := h () [()]
  cases P
  exact hP (List.mem_singleton_self ())

end Audit

/--
info: 'Audit.exists_point_avoid' depends on axioms: [propext,
 Classical.choice,
 Elements.Postulate1,
 Elements.Postulate2,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero]
-/
#guard_msgs in
#print axioms Audit.exists_point_avoid

/--
info: 'Audit.exists_point_on_line_avoid' depends on axioms: [propext,
 Classical.choice,
 Elements.Postulate2,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero]
-/
#guard_msgs in
#print axioms Audit.exists_point_on_line_avoid

/--
info: 'Audit.exists_point_inside_circle_avoid' depends on axioms: [propext,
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
 Elements.Tacit.angle_add_of_inside,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.circles_meet,
 Elements.Tacit.circles_meet_same_side,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.line_unique,
 Elements.Tacit.lines_meet_of_opposite_sides,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero,
 Elements.Tacit.not_on_line_of_same_side,
 Elements.Tacit.pasch2,
 Elements.Tacit.same_ray_of_angle_eq_zero,
 Elements.Tacit.same_side_trans]
-/
#guard_msgs in
#print axioms Audit.exists_point_inside_circle_avoid
