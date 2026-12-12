import Elements.Figure.Basics
import Elements.BookI.Prop02

/-!
# Book I, Proposition 3

Euclid's text, in Heath's translation: [`heath/I/03.md`](../../heath/I/03.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Euclid names the lesser straight line by a single letter, C. In Lean it is the
finite straight line from C₁ to C₂.
-/

namespace Elements.BookI

open Tacit

/-- Given two unequal straight lines, to cut off from the greater a straight line equal to the
less. -/
theorem Prop3 {A B C₁ C₂ : Point} (hC : C₁ ≠ C₂) (h : ‖C₁ C₂‖ < ‖A B‖) :
    ∃ E : Point, Between A E B ∧ ‖A E‖ = ‖C₁ C₂‖ := by
  -- Let AB, C be the two given unequal straight lines, and let AB be the greater of them.
  have hAB : A ≠ B := ne_of_len_gt h
  obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B hAB
  -- Thus it is required to cut off from AB the greater a straight line equal to C the less.
  -- At the point A let AD be placed equal to the straight line C; [I. 2]
  obtain ⟨D, hAD⟩ := Prop2 A C₁ C₂ hC
  have hAD' : A ≠ D := ne_of_len_eq hAD hC
  -- and with centre A and distance AD let the circle DEF be described. [Post. 3]
  obtain ⟨DEF, hA_DEF, hD_DEF⟩ := Postulate3 A D hAD'
  /- Euclid does not say where the circle DEF meets AB. B lies outside it, since
     AB is the greater, and A, the centre, lies inside; so the straight line AB
     cuts the circle at a point E between A and B (System E, Intersections 4). -/
  have hB_out : OutsideCircle B DEF := outside_of_len_gt hA_DEF hD_DEF (by rw [hAD]; exact h)
  obtain ⟨E, hE_DEF, -, hAEB⟩ := line_circle_between (centre_inside hA_DEF) hA_AB hB_out hB_AB
  -- Now, since the point A is the centre of the circle DEF,
  -- AE is equal to AD. [Def. 15]
  have hAE_AD : ‖A E‖ = ‖A D‖ := Definition15 hA_DEF hE_DEF hD_DEF
  -- But C is also equal to AD.
  have hC_AD : ‖C₁ C₂‖ = ‖A D‖ := hAD.symm
  -- Therefore each of the straight lines AE, C is equal to AD; so that AE is also equal to C.
  -- [C.N. 1]
  have hAE_C : ‖A E‖ = ‖C₁ C₂‖ := CommonNotion1 hAE_AD hC_AD
  -- Therefore, given the two straight lines AB, C, from AB the greater AE has been cut off
  -- equal to C the less.
  exact ⟨E, hAEB, hAE_C⟩
  -- (Being) what it was required to do.

/-- I.3 on a straight line produced. Euclid says "let CE be made equal to CD" (I.11), "let
EF be made equal to BE" (I.16), "let DA be made equal to CA" (I.20), each time on a straight
line he is free to produce as far as he needs; Heath's reference at I.11 and I.16 is I.3, and
at I.20 he prints none. I.3 itself cuts
off only from a greater finite straight line. So: AB is produced beyond B further than the
given straight line BC, which stands at B (`produce_longer`), and from the part produced BE
is cut off equal to BC [I. 3]; B lies between A and E (`between_cut`). [I. 3] -/
theorem Prop3.produced {A B C : Point} (hAB : A ≠ B) (hBC : B ≠ C) :
    ∃ E : Point, Between A B E ∧ ‖B E‖ = ‖B C‖ := by
  obtain ⟨X, hABX, hBC_BX⟩ := produce_longer hAB hBC
  obtain ⟨E, hBEX, hBE⟩ := Prop3 (A := B) (B := X) hBC hBC_BX
  exact ⟨E, between_cut hABX hBEX, hBE⟩

/-- Having already produced AB beyond B to X, produce BX further, to a point Y with BY greater
than BC, and cut off BE equal to BC [I. 3], so that B lies between A and E
(`produce_longer_of_between`, `between_cut`). -/
theorem Prop3.produced_of_between {A B X C : Point} (hABX : Between A B X) (hBC : B ≠ C) :
    ∃ E : Point, Between A B E ∧ ‖B E‖ = ‖B C‖ := by
  obtain ⟨Y, hABY, hBC_BY⟩ := produce_longer_of_between hABX hBC
  obtain ⟨E, hBEY, hBE⟩ := Prop3 (A := B) (B := Y) hBC hBC_BY
  exact ⟨E, between_cut hABY hBEY, hBE⟩

/-- Produce the straight line AB beyond B far enough to cut off a segment BE equal to any
given straight line C₁C₂ [I. 3], so that B lies between A and E (`produce_longer_any`,
`between_cut`). -/
theorem Prop3.produced_any {A B C₁ C₂ : Point} (hAB : A ≠ B) (hC : C₁ ≠ C₂) :
    ∃ E : Point, Between A B E ∧ ‖B E‖ = ‖C₁ C₂‖ := by
  obtain ⟨X, hABX, hC_BX⟩ := produce_longer_any hAB hC
  obtain ⟨E, hBEX, hBE⟩ := Prop3 (A := B) (B := X) hC hC_BX
  exact ⟨E, between_cut hABX hBEX, hBE⟩

end Elements.BookI
