import Elements.Figure.Basics
import Elements.BookI.Prop03
import Elements.BookI.Prop04
import Elements.BookI.Prop10
import Elements.BookI.Prop15

/-!
# Book I, Proposition 16

Euclid's text, in Heath's translation: [`heath/I/16.md`](../../heath/I/16.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Euclid proves that the exterior angle ACD is greater than the angle BAC, and
then says "similarly" for the angle ABC, with BC bisected in place of AC.
So the Lean makes the argument once, for any triangle with a side produced, and
uses it twice.
-/

namespace Elements.BookI

open Tacit

/-- In any triangle, if one of the sides be produced, the exterior angle is greater than either of
the interior and opposite angles. -/
theorem Prop16 {A B C D : Point} (hABC : Triangle A B C) (hBCD : Between B C D) :
    ∠ C B A < ∠ A C D ∧ ∠ B A C < ∠ A C D := by
  -- Let ABC be a triangle, and let one side of it BC be produced to D;
  -- I say that the exterior angle ACD is greater than either of the interior and opposite
  -- angles CBA, BAC.
  /- Euclid proves the angle BAC less, and then says "similarly" for CBA. So we give
     his argument for every triangle with a side produced, in his letters, and use it
     twice below. It also hands back the point G on AC produced, which the "similarly"
     needs. -/
  have greater : ∀ {A B C D : Point}, Triangle A B C → Between B C D →
      ∃ G : Point, Between A C G ∧ ∠ B A C < ∠ A C D := by
    intro A B C D hABC hBCD
    have hA_C : A ≠ C := hABC.ne₁₃
    have hB_A : B ≠ A := hABC.ne₁₂.symm
    have hD_C : D ≠ C := ne_of_between (between_symm hBCD)
    obtain ⟨AC, hA_AC, hC_AC, hB_AC⟩ := hABC.acb.side_line
    -- Let AC be bisected at E [I. 10], and let BE be joined and produced in a straight line to
    -- F;
    obtain ⟨E, hAEC, hAE_EC⟩ := Prop10 hA_C
    have hE_AC : OnLine E AC := on_line_of_between_ends hAEC hA_AC hC_AC
    have hB_E : B ≠ E := fun h => hB_AC (h ▸ hE_AC)
    /- BE is joined by Postulate 1 and produced beyond E by Postulate 2, as Euclid joins
       and produces it; how far it must go for I.3 is settled under the next sentence,
       where F is taken. -/
    obtain ⟨BE, hB_BE, hE_BE⟩ := Postulate1 B E hB_E
    obtain ⟨X, -, hBEX, -⟩ := Postulate2 hB_BE hE_BE hB_E []
    -- let EF be made equal to BE [I. 3], let FC be joined [Post. 1], and let AC be drawn through
    -- to G [Post. 2].
    /- BE is already produced beyond E to X (`Postulate2`); `Prop3.produced_of_between`
       produces EX further, to a point Y with EY greater than EB, and cuts off EF equal
       to EB [I. 3], with E between B and F. -/
    obtain ⟨F, hBEF, hEF_EB⟩ := Prop3.produced_of_between hBEX hB_E.symm
    have hF_BE : OnLine F BE := on_line_of_between hBEF hB_BE hE_BE
    have hE_F : E ≠ F := (ne_of_between (between_symm hBEF)).symm
    have hF_AC : ¬ OnLine F AC := fun h =>
      hB_AC ((line_unique hE_F hE_BE hF_BE hE_AC h) ▸ hB_BE)
    /- FC is joined by Postulate 1, as Euclid joins it: F is off AC, on which C lies. Its
       incidences put E off FC and give the triangle ECF. AC is drawn through to G. -/
    obtain ⟨FC, hF_FC, hC_FC⟩ := Postulate1 F C (fun h => hF_AC (h ▸ hC_AC))
    obtain ⟨G, -, hACG, -⟩ := Postulate2 hA_AC hC_AC hA_C []
    -- Then, since AE is equal to EC, and BE to EF,
    have hBE_EF : ‖B E‖ = ‖E F‖ := (len_symm B E).trans hEF_EB.symm
    -- the two sides AE, EB are equal to the two sides CE, EF respectively;
    have hEA_EC : ‖E A‖ = ‖E C‖ := (len_symm E A).trans hAE_EC
    have hEB_EF : ‖E B‖ = ‖E F‖ := (len_symm E B).trans hBE_EF
    -- and the angle AEB is equal to the angle FEC,
    -- for they are vertical angles. [I. 15]
    /- AC and BF cut one another at E, and B is off AC. -/
    have hAEB_FEC : ∠ A E B = ∠ F E C := (Prop15 hAEC hBEF hABC.acb).1
    -- Therefore the base AB is equal to the base FC,
    -- and the triangle ABE is equal to the triangle CFE,
    -- and the remaining angles are equal to the remaining angles respectively, namely those
    -- which the equal sides subtend; [I. 4]
    /- I.4, applied to the triangles EAB and ECF: E and A, and E and C, lie on AC,
       with B and F off it. -/
    have hE_A : E ≠ A := (ne_of_between hAEC).symm
    have hE_C : E ≠ C := (ne_of_between (between_symm hAEC)).symm
    have hEAB : Triangle E A B := (hABC.acb.of_between_left hAEC).bac
    have hE_FC : ¬ OnLine E FC := fun hE =>
      hF_AC (line_unique hE_C hE hC_FC hE_AC hC_AC ▸ hF_FC)
    have hECF : Triangle E C F :=
      (Triangle.of_line hC_FC hF_FC (fun h => hF_AC (h.symm ▸ hC_AC)) hE_FC).cab
    have hAEB_CEF : ∠ A E B = ∠ C E F := hAEB_FEC.trans (angle_symm hE_F.symm hE_C.symm)
    obtain ⟨hAB_CF, hEAB_ECF, hEAB_ECF', hEBA_EFC⟩ := Prop4 hEAB hECF hEA_EC hEB_EF hAEB_CEF
    have hAB_FC : ‖A B‖ = ‖F C‖ := hAB_CF.trans (len_symm C F)
    have : △ A B E = △ C F E := by
      rw [area_rotate A B E, area_rotate C F E]
      exact hEAB_ECF
    have : ∠ E B A = ∠ E F C := hEBA_EFC
    -- therefore the angle BAE is equal to the angle ECF.
    have hBAE_ECF : ∠ B A E = ∠ E C F := (angle_symm hB_A hE_A).trans hEAB_ECF'
    -- But the angle ECD is greater than the angle ECF; [C. N. 5]
    /- Heath's figure shows F within the angle ECD, so that the angle ECD is made up
       of the angles ECF and FCD (`angle_add_of_within`), and FCD, an angle of the
       triangle FCD, is something (`Triangle.angle_pos`). The whole is greater than
       the part [C.N. 5]. -/
    have hCEB := hABC.cab.of_between_left (between_symm hAEC)
    have hFD : SameSideOf F D C E :=
      (OppositeSidesOf.of_between hCEB hBEF).sameSideOf
        (OppositeSidesOf.of_between hCEB.bac hBCD).swap
    obtain ⟨L, hB_L, hC_L, hD_L⟩ := collinear_of_between hBCD
    have hFE : SameSideOf F E C D :=
      (sameSideOf_congr_collinear hABC.ne₂₃.symm hD_C ⟨L, hC_L, hB_L, hD_L⟩).2
        (SameSideOf.of_onRay (OnRay.of_beyond hBEF) (sameSideOf_self hCEB.cab)).swap
    have hECF_ECD : ∠ E C F < ∠ E C D := by
      rw [angle_add_of_within hFD hFE]
      exact CommonNotion5 hFE.triangle.cab.angle_pos
    -- therefore the angle ACD is greater than the angle BAE.
    /- The angle ECD is the angle ACD, since E lies on the ray from C through A
       (`angle_onRay_left`). -/
    have hBAE_ACD : ∠ B A E < ∠ A C D := by
      rw [hBAE_ECF, ← angle_onRay_left (OnRay.of_between (between_symm hAEC)) hD_C]
      exact hECF_ECD
    /- And the angle BAE is the angle BAC, since E lies on the ray from A through C. -/
    have hBAE_BAC : ∠ B A E = ∠ B A C := angle_onRay_right (OnRay.of_between hAEC) hB_A
    exact ⟨G, hACG, hBAE_BAC ▸ hBAE_ACD⟩
  /- Euclid's argument, in his own figure: the angle ACD is greater than the angle BAC,
     and AC is drawn through to G. -/
  obtain ⟨G, hACG, hBAC_ACD⟩ := greater hABC hBCD
  -- Similarly also, if BC be bisected, the angle BCG, that is, the angle ACD [I. 15], can be
  -- proved greater than the angle ABC as well.
  /- The same argument for the triangle BAC, with AC produced to G: now BC is bisected,
     and the exterior angle is BCG. -/
  obtain ⟨-, -, hABC_BCG⟩ := greater hABC.bac hACG
  /- AG and BD cut one another at C, and B is off AG: the vertical angles BCG and
     ACD are equal. [I. 15] -/
  have hAGB : Triangle A G B := hABC.acb.of_between_extend hACG
  have hBCG_ACD : ∠ B C G = ∠ A C D := (Prop15 hACG hBCD hAGB).2
  have hCBA_ACD : ∠ C B A < ∠ A C D := by
    rw [angle_symm hABC.ne₂₃.symm hABC.ne₁₂, ← hBCG_ACD]
    exact hABC_BCG
  -- Therefore etc.
  exact ⟨hCBA_ACD, hBAC_ACD⟩
  -- Q. E. D.

end Elements.BookI
