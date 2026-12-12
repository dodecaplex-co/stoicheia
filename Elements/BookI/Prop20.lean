import Elements.Figure.Basics
import Elements.BookI.Prop03
import Elements.BookI.Prop05
import Elements.BookI.Helpers
import Elements.BookI.Prop19

/-!
# Book I, Proposition 20

Euclid's text, in Heath's translation: [`heath/I/20.md`](../../heath/I/20.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Euclid proves that BA, AC are greater than BC, and then says "similarly" for
the other two pairs of sides. So the Lean makes his argument once, for any
triangle, and uses it three times, naming the triangle from a different corner
each time.
-/

namespace Elements.BookI

open Tacit

/-- In any triangle two sides taken together in any manner are greater than the remaining one. -/
theorem Prop20 {A B C : Point} (hABC : Triangle A B C) :
    ‖B C‖ < ‖B A‖ + ‖A C‖ ∧ ‖A C‖ < ‖A B‖ + ‖B C‖ ∧ ‖A B‖ < ‖B C‖ + ‖C A‖ := by
  -- For let ABC be a triangle;
  -- I say that in the triangle ABC two sides taken together in any manner are greater than the
  -- remaining one, namely
  -- BA, AC greater than BC,
  -- AB, BC greater than AC,
  -- BC, CA greater than AB.
  /- Euclid proves the first, and says "similarly" for the other two. So we give his
     argument for every triangle, in his letters, and use it three times below. -/
  have greater : ∀ {A B C : Point}, Triangle A B C → ‖B C‖ < ‖B A‖ + ‖A C‖ := by
    intro A B C hABC
    have hB_A : B ≠ A := hABC.ne₁₂.symm
    have hA_C : A ≠ C := hABC.ne₁₃
    obtain ⟨BA, hB_BA, hA_BA, -⟩ := hABC.bac.side_line
    -- For let BA be drawn through to the point D,
    /- To draw BA through is to produce it (Heath, vol. 1, p. 280, on the same word in
       I.16): BA is produced beyond A by Postulate 2. How far it must go for the cut is
       settled under the next sentence, where D is taken. -/
    obtain ⟨X, -, hBAX, -⟩ := Postulate2 hB_BA hA_BA hB_A []
    -- let DA be made equal to CA, and let DC be joined.
    /- Heath gives no reference here, but "let DA be made equal" is I.3's work, as in
       I.11 and I.16: BA is already produced beyond A to X (`Postulate2`), and
       `Prop3.produced_of_between` produces AX further, to a point Y with AY greater than
       AC, and cuts off AD equal to AC [I. 3], with A between B and D. DC is joined by
       Postulate 1, as Euclid joins it: D is on BA, and C off it. Its incidences put A off
       DC, giving the triangle ADC. -/
    obtain ⟨D, hBAD, hAD_AC⟩ := Prop3.produced_of_between hBAX hA_C
    have hD_C : D ≠ C := fun e =>
      hABC.bac.off_line hB_BA hA_BA (e ▸ on_line_of_between hBAD hB_BA hA_BA)
    obtain ⟨DC, hD_DC, hC_DC⟩ := Postulate1 D C hD_C
    -- Then, since DA is equal to AC,
    have hDA_AC : ‖D A‖ = ‖A C‖ := (len_symm D A).trans hAD_AC
    -- the angle ADC is also equal to the angle ACD; [I. 5]
    have hADC : Triangle A D C := (Triangle.of_line hD_DC hC_DC hD_C fun hA =>
      hABC ⟨DC, hA, on_line_of_between (between_symm hBAD) hD_DC hA, hC_DC⟩).cab
    have hADC_ACD : ∠ A D C = ∠ A C D :=
      Prop5.base hADC (by rw [← len_symm D A]; exact hDA_AC)
    -- therefore the angle BCD is greater than the angle ADC. [C. N. 5]
    /- Greater than the angle ACD, which is equal to it: CA falls within the angle
       BCD, since A lies between B and D, so that the angle BCD is made up of the
       angles BCA and ACD (`angle_add_of_between`); the angle BCA, an angle of the
       triangle ABC, is something (`Triangle.angle_pos`); and the whole is greater
       than the part. -/
    have hBDC : Triangle B D C := hABC.bac.of_between_extend hBAD
    have hADC_BCD : ∠ A D C < ∠ B C D := by
      rw [hADC_ACD, angle_add_of_between hBDC hBAD, add_comm]
      exact CommonNotion5 hABC.bca.angle_pos
    -- And, since DCB is a triangle having the angle BCD greater than the angle BDC,
    /- The angle BDC is the angle ADC, since A lies on the ray from D through B
       (`angle_onRay_left`). -/
    have hDCB : Triangle D C B := hBDC.bca
    have hBDC_BCD : ∠ B D C < ∠ B C D := by
      rw [← angle_onRay_left (OnRay.of_between (between_symm hBAD)) hD_C.symm]
      exact hADC_BCD
    -- and the greater angle is subtended by the greater side, [I. 19]
    /- I.19 for the triangle BCD, named from B: the angle at C is greater than the
       angle at D, so the side BD, opposite C, is greater than the side BC, opposite
       D. -/
    have hBC_BD : ‖B C‖ < ‖B D‖ :=
      Prop19 hDCB.cba (by rw [angle_symm hD_C.symm (ne_of_between_ends hBAD)]; exact hBDC_BCD)
    -- therefore DB is greater than BC.
    have hBC_DB : ‖B C‖ < ‖D B‖ := by rw [len_symm D B]; exact hBC_BD
    -- But DA is equal to AC;
    /- And DB is BA and AD together, since A lies between B and D (System E,
       Diagram-segment 1); so DB is BA and AC together. -/
    have hDB : ‖D B‖ = ‖B A‖ + ‖A C‖ := by
      rw [← hDA_AC, len_symm D A, len_add_of_between hBAD, len_symm D B]
    -- therefore BA, AC are greater than BC.
    rw [← hDB]
    exact hBC_DB
  /- Euclid's argument, in his own figure: BA, AC are greater than BC. -/
  have hBC : ‖B C‖ < ‖B A‖ + ‖A C‖ := greater hABC
  -- Similarly we can prove that AB, BC are also greater than CA, and BC, CA than AB.
  /- The same argument for the triangle BAC, with AB drawn through beyond B, and for
     the triangle CBA, with BC drawn through beyond C. -/
  have hAC : ‖A C‖ < ‖A B‖ + ‖B C‖ := greater hABC.bac
  have hAB : ‖A B‖ < ‖B C‖ + ‖C A‖ := by
    rw [len_symm A B]
    exact greater hABC.cba
  -- Therefore etc.
  exact ⟨hBC, hAC, hAB⟩
  -- Q. E. D.

end Elements.BookI
