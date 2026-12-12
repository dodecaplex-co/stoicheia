import Elements.Figure.Basics
import Elements.BookI.Prop05
import Elements.BookI.Helpers

/-!
# Book I, Proposition 7

Euclid's text, in Heath's translation: [`heath/I/07.md`](../../heath/I/07.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Euclid draws one figure: the straight lines AD and CB cross, so that CB falls
within the angle ACD and DA within the angle CDB. Of C and D, one lies within the
angle that AB makes with the straight line to the other, so AD meets BC or AC meets
BD (`SameSideOf.crossbar_or`); the letters are taken so that it is AD and BC, at Y. If Y falls
between A and D, it is Euclid's figure, and his sentences are proved as he writes
them. If D falls short of Y, within the triangle ABC, it is the case Proclus answers
(`Prop7.short`).
-/

namespace Elements.BookI

open Tacit

/-! ## What Euclid reads off the figure -/

/-- AD meets BC at Y, between B and C. Then Y falls between A and D, as in Euclid's
figure. It is not D, which is off BC. And D does not fall short of it: that is the case
Euclid leaves out, answered as Proclus answers it (Heath, vol. 1, p. 260). Produce AC to
E. Since AC is equal to AD, the angles ECD, YDC under the base of the triangle ACD are
equal [I. 5]. But the angle ECD is greater than the angle BCD, and the angle BDC than
the angle YDC; so the angle BDC is greater by far than the angle BCD; and, since DB is
equal to CB, it is also equal to it [I. 5]. -/
theorem Prop7.short {A B C D Y : Point} (hACD : Triangle A C D) (hBCD : Triangle B C D)
    (hCA : ‖C A‖ = ‖D A‖) (hCB : ‖C B‖ = ‖D B‖) (hBYC : Between B Y C) (hY : OnRay Y A D) :
    Between A Y D := by
  obtain ⟨hAD, hYA, ⟨R, hAR, hDR, hYR⟩, hYAD⟩ := hY
  obtain ⟨Q, hBQ, hCQ⟩ := Postulate1 B C hBCD.ne₁₂
  have hDY : D ≠ Y := fun e =>
    hBCD.off_line hBQ hCQ (e ▸ on_line_of_between_ends hBYC hBQ hCQ)
  rcases between_cases hAD hDY hYA.symm hAR hDR hYR with hADY | h | h
  · exfalso
    have hne : C ≠ D := hACD.ne₂₃
    have hAC_AD : ‖A C‖ = ‖A D‖ := by rw [len_symm A C, hCA, len_symm D A]
    have hBC_BD : ‖B C‖ = ‖B D‖ := by rw [len_symm B C, hCB, len_symm D B]
    /- We produce AC to E [Post. 2]; AD is produced to Y already. The angles under
       the base are equal. [I. 5] -/
    obtain ⟨E, hACE⟩ := produce hACD.ne₁₂
    have hunder : ∠ D C E = ∠ C D Y := (Prop5 hACD hAC_AD).2 hACE hADY
    /- CB falls within the angle ECD: Y, on CB, is on E's side of CD, both being
       beyond it from A, and on D's side of AC (System E, Pasch 2 and 3). -/
    have hYE : SameSideOf Y E C D :=
      (OppositeSidesOf.of_between hACD.bca hADY).sameSideOf
        (OppositeSidesOf.of_between hACD.cba hACE).swap
    obtain ⟨L, hA_L, hC_L, hE_L⟩ := collinear_of_between hACE
    have hYD : SameSideOf Y D C E :=
      (sameSideOf_congr_collinear hACD.ne₁₂.symm (ne_of_between (between_symm hACE))
        ⟨L, hC_L, hA_L, hE_L⟩).2
        (SameSideOf.of_onRay (OnRay.of_beyond hADY) (sameSideOf_self hACD)).swap
    /- But the angle ECD is greater than the angle BCD; [C.N. 5] -/
    have h₁ : ∠ B C D < ∠ D C E := by
      rw [angle_symm hBCD.ne₁₂ hne.symm,
        ← angle_onRay_right (OnRay.of_between (between_symm hBYC)) hne.symm]
      exact angle_lt_of_within hYE hYD
    /- therefore the angle YDC is also greater than the angle BCD; and the angle BDC
       is greater by far, for Y lies between B and C (`angle_lt_of_between`). -/
    rw [hunder, angle_symm hne hDY.symm] at h₁
    have h₃ : ∠ B C D < ∠ B D C := lt_trans h₁ (angle_lt_of_between hBCD hBYC)
    /- Again, since DB is equal to CB, the angle BDC is equal to the angle BCD [I. 5]:
       which is impossible. -/
    rw [Prop5.base hBCD hBC_BD] at h₃
    exact lt_irrefl _ h₃
  · exact absurd (between_symm h) hYAD
  · exact h

/-- Given two straight lines constructed on a straight line (from its extremities) and meeting in a
point, there cannot be constructed on the same straight line (from its extremities), and on the
same side of it, two other straight lines meeting in another point and equal to the former two
respectively, namely each to that which has the same extremity with it. -/
theorem Prop7 {A B C D : Point} (hCD : SameSideOf C D A B) (hCA : ‖C A‖ = ‖D A‖)
    (hCB : ‖C B‖ = ‖D B‖) :
    C = D := by
  -- For, if possible, given two straight lines AC, CB constructed on the straight line AB and
  -- meeting at the point C, let two other straight lines AD, DB be constructed on the same
  -- straight line AB, on the same side of it, meeting in another point D and equal to the
  -- former two respectively, namely each to that which has the same extremity with it, so that
  -- CA is equal to DA which has the same extremity A with it, and CB to DB which has the same
  -- extremity B with it; and let CD be joined.
  apply Classical.byContradiction
  intro hne
  /- Euclid draws one figure, in which the straight lines AD and CB cross. Either AD
     meets BC, or AC meets BD (`SameSideOf.crossbar_or`); in the second case it is the first with
     the letters C and D exchanged, so we exchange them. From here on, C and D are named
     as in Euclid's figure, and Y is the point where AD meets BC. It falls between A and
     D, as he draws it: were D short of it, within the triangle ABC, that is the case
     Proclus answers with the second part of I. 5 (`Prop7.short`). CD is then joined by
     Postulate 1, as Euclid joins it, C and D being distinct by the supposition. -/
  obtain ⟨C, D, hCD, hCA, hCB, hne, Y, hBYC, hY⟩ :
      ∃ C D : Point, SameSideOf C D A B ∧ ‖C A‖ = ‖D A‖ ∧ ‖C B‖ = ‖D B‖ ∧ C ≠ D ∧
        ∃ Y : Point, Between B Y C ∧ OnRay Y A D := by
    rcases hCD.crossbar_or (Triangle.of_sameSideOf_len_eq hCD hCA hne) with h | h
    · exact ⟨C, D, hCD, hCA, hCB, hne, h⟩
    · exact ⟨D, C, SameSideOf.symm hCD, hCA.symm, hCB.symm, Ne.symm hne, h⟩
  obtain ⟨CD, hC_CD, hD_CD⟩ := Postulate1 C D hne
  have hACD : Triangle A C D := Triangle.of_sameSideOf_len_eq hCD hCA hne
  have hBCD : Triangle B C D := Triangle.of_sameSideOf_len_eq (SameSideOf.swap hCD) hCB hne
  have hAYD : Between A Y D := Prop7.short hACD hBCD hCA hCB hBYC hY
  -- Then, since AC is equal to AD,
  have hAC_AD : ‖A C‖ = ‖A D‖ := by rw [len_symm A C, hCA, len_symm D A]
  -- the angle ACD is also equal to the angle ADC; [I. 5]
  /- Only the angles at the base are wanted: I.5's first clause (`Prop5.base`). -/
  have hACD_ADC : ∠ A C D = ∠ A D C := Prop5.base hACD hAC_AD
  -- therefore the angle ADC is greater than the angle DCB;
  /- Heath: "It would be natural to insert here the step 'but the angle ACD is greater than
     the angle BCD. [C. N. 5.]'" (vol. 1, p. 260). It rests on what the figure shows: CB
     falls within the angle ACD, for it passes through Y, between A and D
     (angle addition along the joined line CD, followed by Common Notion 5). -/
  have hDCB_ADC : ∠ D C B < ∠ A D C := by
    rw [← hACD_ADC, angle_symm (Ne.symm hne) hBCD.ne₁₂,
      ← angle_onRay_left (OnRay.of_between (between_symm hBYC)) (Ne.symm hne)]
    obtain ⟨AC, hA_AC, hC_AC⟩ := collinear_of_two A C
    have hY_AC : ¬ OnLine Y AC := fun hY =>
      hACD.off_line hA_AC hC_AC (on_line_of_between hAYD hA_AC hY)
    have hY_CD : ¬ OnLine Y CD := fun hY =>
      hACD.bca.off_line hC_CD hD_CD
        (on_line_of_between (between_symm hAYD) hD_CD hY)
    have hAC_CD : AC ≠ CD := fun e => hACD.bca.off_line hC_CD hD_CD (e ▸ hA_AC)
    have hadd : ∠ A C D = ∠ A C Y + ∠ Y C D :=
      angle_add_of_inside hC_AC hC_CD hA_AC hD_CD hACD.ne₁₂.symm hne hY_AC hY_CD hAC_CD
        (same_side_symm (pasch2 (between_symm hAYD) hD_CD hY_CD))
        (same_side_symm (pasch2 hAYD hA_AC hY_AC))
    rw [hadd, add_comm]
    exact CommonNotion5 (Triangle.of_line hA_AC hC_AC hACD.ne₁₂ hY_AC).angle_pos
  -- therefore the angle CDB is much greater than the angle DCB.
  /- DA falls within the angle CDB, for it passes through Y, between B and C; so the
     angle CDB is greater than the angle CDA. [C.N. 5] -/
  have hDCB_CDB : ∠ D C B < ∠ C D B := by
    refine lt_trans hDCB_ADC ?_
    rw [angle_symm hne hBCD.ne₁₃,
      ← angle_onRay_left (OnRay.of_between (between_symm hAYD)) hne]
    exact angle_lt_of_between hBCD hBYC
  -- Again, since CB is equal to DB,
  have hBC_BD : ‖B C‖ = ‖B D‖ := by rw [len_symm B C, hCB, len_symm D B]
  -- the angle CDB is also equal to the angle DCB.
  have hCDB_DCB : ∠ C D B = ∠ D C B := by
    rw [angle_symm hne hBCD.ne₁₃, ← Prop5.base hBCD hBC_BD, angle_symm hBCD.ne₁₂ (Ne.symm hne)]
  -- But it was also proved much greater than it:
  rw [hCDB_DCB] at hDCB_CDB
  -- which is impossible.
  exact lt_irrefl _ hDCB_CDB
  -- Therefore etc.
  -- Q. E. D.

end Elements.BookI
