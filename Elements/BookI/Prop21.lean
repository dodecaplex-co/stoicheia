import Elements.Figure.Basics
import Elements.BookI.Prop16
import Elements.BookI.Prop20

/-!
# Book I, Proposition 21

Euclid's text, in Heath's translation: [`heath/I/21.md`](../../heath/I/21.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

"Within the triangle" is `InsideTriangle D A B C`: D is on A's side of BC, on
B's side of CA, and on C's side of AB. Euclid's one construction, "let BD be
drawn through to E", needs the crossbar of Book Zero to make BD reach AC at all,
and the order step below to make D lie between B and E. After that
the proof is two applications of I.20, each with a little adding, and two of
I.16, with the angles read along their rays.
-/

namespace Elements.BookI

open Tacit

/-- If on one of the sides of a triangle, from its extremities, there be constructed two straight
lines meeting within the triangle, the straight lines so constructed will be less than the
remaining two sides of the triangle, but will contain a greater angle. -/
theorem Prop21 {A B C D : Point} (hABC : Triangle A B C) (hD : InsideTriangle D A B C) :
    ‖B D‖ + ‖D C‖ < ‖B A‖ + ‖A C‖ ∧ ∠ B A C < ∠ B D C := by
  -- On BC, one of the sides of the triangle ABC, from its extremities B, C, let the two
  -- straight lines BD, DC be constructed meeting within the triangle;
  /- The statement hands us D within the triangle. -/
  -- I say that BD, DC are less than the remaining two sides of the triangle BA, AC, but
  -- contain an angle BDC greater than the angle BAC.
  -- For let BD be drawn through to E.
  /- To draw BD through is to produce it (Heath, vol. 1, p. 280, on the same word in
     I.16). D, within the triangle, is off BC, so it is not B: BD is drawn by
     Postulate 1 and produced beyond D by Postulate 2, as Euclid draws it through.
     The crossbar makes BD produced cross AC at E; the order step below puts D
     between B and E. ABE and EDC are then sub-triangles (`Triangle.of_between_*`). -/
  have hB_D : B ≠ D := hD.1.triangle.ne₁₃
  obtain ⟨BD, hB_BD, hD_BD⟩ := Postulate1 B D hB_D
  obtain ⟨X, hX_BD, hBDX, -⟩ := Postulate2 hB_BD hD_BD hB_D []
  have hXray : OnRay X B D := OnRay.of_beyond hBDX
  obtain ⟨E, hAEC, hEray⟩ :=
    crossbar (SameSideOf.of_onRay hXray hD.2.2.swap) (SameSideOf.of_onRay hXray hD.1)
  have hE_BD : OnLine E BD := hEray.onLine hB_BD hX_BD
  have hBDE : Between B D E := by
    obtain ⟨L, hA_L, hC_L⟩ := collinear_of_two A C
    have hE_L : OnLine E L := on_line_of_between_ends hAEC hA_L hC_L
    have hBD_L : SameSide D B L := hD.2.1.swap.sameSide hA_L hC_L
    have hDE : D ≠ E := fun e => not_on_line_of_same_side hBD_L (e ▸ hE_L)
    rcases between_cases hB_D hDE hEray.2.1.symm hB_BD hD_BD hE_BD with h | h | h
    · exact h
    · exact False.elim (hXray.symm.not_between hEray h)
    · exact False.elim (pasch3 h hE_L (same_side_symm hBD_L))
  have hA_E : A ≠ E := ne_of_between hAEC
  have hB_E : B ≠ E := ne_of_between_ends hBDE
  have hD_E : D ≠ E := (ne_of_between (between_symm hBDE)).symm
  have hAEB : Triangle A E B := hABC.acb.of_between_left hAEC
  have hEDC : Triangle E D C :=
    (hABC.cab.of_between_left (between_symm hAEC)).bac.acb.of_between_left (between_symm hBDE)
  -- Then, since in any triangle two sides are greater than the remaining one, [I. 20]
  -- therefore, in the triangle ABE, the two sides AB, AE are greater than BE.
  have hBE_lt : ‖B E‖ < ‖B A‖ + ‖A E‖ := (Prop20 hAEB.acb).1
  -- Let EC be added to each;
  have hBEC : ‖B E‖ + ‖E C‖ < ‖B A‖ + ‖A E‖ + ‖E C‖ := add_lt_add_right ‖E C‖ hBE_lt
  -- therefore BA, AC are greater than BE, EC.
  /- AE and EC together make up AC, since E lies between A and C. -/
  have hBA_AC : ‖B E‖ + ‖E C‖ < ‖B A‖ + ‖A C‖ := by
    rw [← len_add_of_between hAEC, ← add_assoc]
    exact hBEC
  -- Again, since, in the triangle CED,
  have hCED : Triangle C E D := hEDC.cab
  -- the two sides CE, ED are greater than CD,
  have hCD_lt : ‖C D‖ < ‖C E‖ + ‖E D‖ := (Prop20 hCED).2.1
  -- let DB be added to each;
  have hCDB : ‖C D‖ + ‖D B‖ < ‖C E‖ + ‖E D‖ + ‖D B‖ := add_lt_add_right ‖D B‖ hCD_lt
  -- therefore CE, EB are greater than CD, DB.
  /- ED and DB together make up EB, since D lies between E and B. -/
  have hCE_EB : ‖C D‖ + ‖D B‖ < ‖C E‖ + ‖E B‖ := by
    rw [← len_add_of_between (between_symm hBDE), ← add_assoc]
    exact hCDB
  -- But BA, AC were proved greater than BE, EC;
  -- therefore BA, AC are much greater than BD, DC.
  /- BD, DC are CD, DB taken the other way round, and BE, EC are CE, EB. -/
  have hsides : ‖B D‖ + ‖D C‖ < ‖B A‖ + ‖A C‖ := by
    have h₁ : ‖B D‖ + ‖D C‖ = ‖C D‖ + ‖D B‖ := by
      rw [add_comm, len_symm D C, len_symm B D]
    have h₂ : ‖C E‖ + ‖E B‖ = ‖B E‖ + ‖E C‖ := by
      rw [add_comm, len_symm C E, len_symm E B]
    rw [h₁]
    exact lt_trans (h₂ ▸ hCE_EB) hBA_AC
  -- Again, since in any triangle the exterior angle is greater than the interior and opposite
  -- angle, [I. 16]
  -- therefore, in the triangle CDE,
  -- the exterior angle BDC is greater than the angle CED.
  /- In the triangle CDE the side ED is produced to B.
     I.16 reads both angles the other way round, as DEC and CDB. -/
  have hCED_BDC : ∠ C E D < ∠ B D C := by
    rw [angle_symm (ne_of_between (between_symm hAEC)) hD_E,
      angle_symm (ne_of_between hBDE) hEDC.ne₂₃.symm]
    exact (Prop16 hCED (between_symm hBDE)).1
  -- For the same reason, moreover, in the triangle ABE also,
  /- In the triangle ABE the side AE is produced to C. -/
  have hBAE : Triangle B A E := hAEB.cab
  -- the exterior angle CEB is greater than the angle BAC.
  /- I.16 gives the angle EAB less than BEC. The angle EAB, read the other way
     round, is BAE, and that is the angle BAC, since E lies on the ray from A
     through C. -/
  have hBAC_CEB : ∠ B A C < ∠ C E B := by
    rw [← angle_onRay_right (OnRay.of_between hAEC) hABC.ne₁₂.symm,
      angle_symm hABC.ne₁₂.symm hA_E.symm,
      angle_symm (ne_of_between (between_symm hAEC)) hB_E]
    exact (Prop16 hBAE hAEC).1
  -- But the angle BDC was proved greater than the angle CEB;
  /- The angle CED is the angle CEB, since D lies on the ray from E through
     B. -/
  have hCEB_BDC : ∠ C E B < ∠ B D C := by
    rw [← angle_onRay_right (OnRay.of_between (between_symm hBDE)) (ne_of_between (between_symm hAEC))]
    exact hCED_BDC
  -- therefore the angle BDC is much greater than the angle BAC.
  have hangle : ∠ B A C < ∠ B D C := lt_trans hBAC_CEB hCEB_BDC
  -- Therefore etc.
  exact ⟨hsides, hangle⟩
  -- Q. E. D.

end Elements.BookI
