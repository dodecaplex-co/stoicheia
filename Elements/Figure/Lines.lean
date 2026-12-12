import Elements.Figure.Lengths
import Elements.Figure.Incidence
import Elements.Figure.RuleBase

/-!
# Book Zero: points on a straight line

Euclid reads the order of points on a straight line straight off his figure: that some
straight line passes through two points, which point lies between which, that a finite
straight line can always be produced, and produced far enough to cut a given length from it.
These are those readings, proved from Postulates 1 and 2 and System E's rules for points and
for "between" (Avigad, Dean and Mumma, §3.3 and §3.4); the last also draws a circle (Post. 3)
and compares lengths, by Definition 15, C.N. 5 and System E's rules for circles and lengths.
-/

namespace Elements

open Tacit

variable {A B C D : Point}

/-- Every point lies on some straight line. -/
theorem exists_line_through (A : Point) : ∃ L : Line, OnLine A L := by
  obtain ⟨B, hB⟩ := exists_point [A]
  have hAB : A ≠ B := fun h => hB (h ▸ List.mem_singleton_self A)
  obtain ⟨L, hA, -⟩ := Postulate1 A B hAB
  exact ⟨L, hA⟩

/-- Any two points lie on some straight line. -/
theorem collinear_of_two (A B : Point) : ∃ L : Line, OnLine A L ∧ OnLine B L := by
  by_cases h : A = B
  · subst h
    obtain ⟨L, hL⟩ := exists_line_through A
    exact ⟨L, hL, hL⟩
  · exact Postulate1 A B h

/-- Three points, one between the other two, lie on one straight line. -/
theorem collinear_of_between (h : Between A B C) : Collinear A B C := by
  obtain ⟨L, hA, hC⟩ := Postulate1 A C (ne_of_between_ends h)
  exact ⟨L, hA, on_line_of_between_ends h hA hC, hC⟩

/-- Order on a straight line: if B is between A and C, and C is between A
and D, then C is between B and D. -/
theorem between_inner (h₁ : Between A B C) (h₂ : Between A C D) : Between B C D := by
  obtain ⟨L, hA, hC⟩ := Postulate1 A C (ne_of_between_ends h₁)
  have hB : OnLine B L := on_line_of_between_ends h₁ hA hC
  have hD : OnLine D L := on_line_of_between h₂ hA hC
  have hBC : B ≠ C := (ne_of_between (between_symm h₁)).symm
  have hCD : C ≠ D := (ne_of_between (between_symm h₂)).symm
  have hBD : B ≠ D := by
    rintro rfl
    exact not_between_of_between (between_symm h₂) (between_symm h₁)
  /- Of the three points B, C, D one is between the other two; only C can be. -/
  rcases between_cases hBC hCD hBD hB hC hD with h | h | h
  · exact h
  · exact absurd (between_of_between_left (between_symm h₂) (between_symm h))
      (not_between_of_between_between h (between_symm h₁))
  · exact absurd (between_of_between_left (between_symm h₁) (between_symm h))
      (not_between_of_between (between_symm h₂))

/-- Cutting off beyond a point: if B is between A and C, and D between B and
C, then B is between A and D. This is the step after "let EF be made equal to
BE [I. 3]" (I.16), on a straight line produced: what is cut off from BC still lies
beyond B. -/
theorem between_cut (h₁ : Between A B C) (h₂ : Between B D C) : Between A B D :=
  between_symm (between_inner (between_symm h₂) (between_symm h₁))

/-- A finite straight line AB can be produced beyond B. [Post. 1, Post. 2] -/
theorem produce (h : A ≠ B) : ∃ C : Point, Between A B C := by
  obtain ⟨L, hA, hB⟩ := Postulate1 A B h
  obtain ⟨C, -, hC, -⟩ := Postulate2 hA hB h []
  exact ⟨C, hC⟩

/-- Room to cut off. A finite straight line AB can be produced beyond B further
than a given straight line BC from B. Postulate 2 produces a straight line but
never says how far, and I.3 cuts off only from a *greater* straight line; so an
instruction such as I.16's "let EF be made equal to BE [I. 3]", on a straight line
produced, needs this first; `Prop3.produced` (for I.11) and `produce_longer_any` (for I.22,
through `Prop3.produced_any`) call it too. Describe the circle with centre B and distance BC
[Post. 3]; the straight line AB, produced beyond the centre, cuts it at some Y
(System E, Intersections 5); and BY, produced a little further still to X
[Post. 2], is greater than BY, that is, than BC [Def. 15, C.N. 5]. -/
theorem produce_longer (hAB : A ≠ B) (hBC : B ≠ C) :
    ∃ X : Point, Between A B X ∧ ‖B C‖ < ‖B X‖ := by
  obtain ⟨α, hB_α, hC_α⟩ := Postulate3 B C hBC
  obtain ⟨L, hA_L, hB_L⟩ := Postulate1 A B hAB
  obtain ⟨Y, hY_α, -, hYBA⟩ := line_circle_beyond (centre_inside hB_α) hB_L hA_L hAB
  obtain ⟨X, hBYX⟩ := produce (ne_of_between hYBA).symm
  refine ⟨X, between_of_between_right (between_symm hYBA) hBYX, ?_⟩
  rw [Definition15 hB_α hC_α hY_α]
  exact len_lt_of_between hBYX

/-- Produce the straight line `A B` beyond `B` to a point `X` so that `B X` is greater than any
given straight line `C₁ C₂` (`produce_longer`). If `C₁ = B`, one application suffices; otherwise
produce `B C₁` beyond `C₁` past `C₁ C₂`, and then produce `A B` beyond `B` past that produced
segment. -/
theorem produce_longer_any {A B C₁ C₂ : Point} (hAB : A ≠ B) (hC : C₁ ≠ C₂) :
    ∃ X : Point, Between A B X ∧ ‖C₁ C₂‖ < ‖B X‖ := by
  by_cases hBC₁ : C₁ = B
  · subst C₁
    exact produce_longer hAB hC
  · obtain ⟨Y, hBC₁Y, hCY⟩ := produce_longer (Ne.symm hBC₁) hC
    obtain ⟨X, hABX, hBX⟩ := produce_longer hAB (ne_of_between_ends hBC₁Y)
    have hCY_BY : ‖C₁ Y‖ < ‖B Y‖ := by
      have h := len_lt_of_between (between_symm hBC₁Y)
      rw [len_symm Y C₁, len_symm Y B] at h
      exact h
    exact ⟨X, hABX, lt_trans hCY (lt_trans hCY_BY hBX)⟩

/-- Given `A B` already produced beyond `B` to `X`, produce `B X` further to `Y` so that `Y`
lies beyond `B` from `A` and `B Y` is greater than `B C`. -/
theorem produce_longer_of_between {A B X C : Point} (hABX : Between A B X) (hBC : B ≠ C) :
    ∃ Y : Point, Between A B Y ∧ ‖B C‖ < ‖B Y‖ := by
  obtain ⟨Y, hBXY, hBC_XY⟩ :=
    produce_longer_any (ne_of_between (between_symm hABX)).symm hBC
  have hXY_BY : ‖X Y‖ < ‖B Y‖ := by
    have h := len_lt_of_between (between_symm hBXY)
    rw [len_symm Y X, len_symm Y B] at h
    exact h
  exact ⟨Y, between_of_between_right hABX hBXY, lt_trans hBC_XY hXY_BY⟩

end Elements
