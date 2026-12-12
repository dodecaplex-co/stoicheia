import Elements.Figure.Basics
import Elements.BookI.Prop03
import Elements.BookI.Prop05
import Elements.BookI.Helpers
import Elements.BookI.Prop16

/-!
# Book I, Proposition 18

Euclid's text, in Heath's translation: [`heath/I/18.md`](../../heath/I/18.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Heath's references are I.3 and I.16. The step "the angle ADB is equal to the
angle ABD, since the side AB is equal to AD" has none: it is I.5, and the Lean
imports it.
-/

namespace Elements.BookI

open Tacit

/-- In any triangle the greater side subtends the greater angle. -/
theorem Prop18 {A B C : Point} (hABC : Triangle A B C) (h : ‖A B‖ < ‖A C‖) :
    ∠ B C A < ∠ A B C := by
  -- For let ABC be a triangle having the side AC greater than AB;
  have hA_B : A ≠ B := hABC.ne₁₂
  have hB_C : B ≠ C := hABC.ne₂₃
  have hA_C : A ≠ C := hABC.ne₁₃
  -- I say that the angle ABC is also greater than the angle BCA.
  -- For, since AC is greater than AB, let AD be made equal to AB [I. 3], and let BD be joined.
  /- I.3 cuts off from AC, beginning at A, a straight line AD equal to AB; D lies
     between A and C. BD is joined by Postulate 1, as Euclid joins it: D is on AC,
     and B off it. -/
  obtain ⟨D, hADC, hAD_AB⟩ := Prop3 hA_B h
  have hA_D : A ≠ D := ne_of_between hADC
  have hB_D : B ≠ D := fun e => by
    obtain ⟨L, hA, hD, hC⟩ := collinear_of_between hADC
    exact hABC ⟨L, hA, e ▸ hD, hC⟩
  obtain ⟨BD, hB_BD, hD_BD⟩ := Postulate1 B D hB_D
  -- Then, since the angle ADB is an exterior angle of the triangle BCD,
  /- BCD is a triangle, since C and A lie off BD;
     and its side CD is produced to A, since D lies between C and A. -/
  have hBCD : Triangle B C D := (Triangle.of_line hB_BD hD_BD hB_D fun hC =>
    hABC ⟨BD, on_line_of_between (between_symm hADC) hC hD_BD, hB_BD, hC⟩).acb
  have hCDA : Between C D A := between_symm hADC
  -- it is greater than the interior and opposite angle DCB. [I. 16]
  have hDCB_BDA : ∠ D C B < ∠ B D A := (Prop16 hBCD hCDA).1
  /- I.16 names the exterior angle BDA; read from the other arm, it is ADB. -/
  have hDCB_ADB : ∠ D C B < ∠ A D B := by
    rw [angle_symm hB_D hA_D] at hDCB_BDA
    exact hDCB_BDA
  -- But the angle ADB is equal to the angle ABD,
  -- since the side AB is equal to AD;
  /- This is I.5 (`Prop5.base`), for the isosceles triangle ABD. -/
  have hABD : Triangle A B D := (Triangle.of_line hB_BD hD_BD hB_D fun hA =>
    hABC ⟨BD, hA, hB_BD, on_line_of_between hADC hA hD_BD⟩).cab
  have hAB_AD : ‖A B‖ = ‖A D‖ := hAD_AB.symm
  have hABD_ADB : ∠ A B D = ∠ A D B := Prop5.base hABD hAB_AD
  -- therefore the angle ABD is also greater than the angle ACB;
  /- The angle DCB is the angle ACB, since D lies on the ray from C through A. -/
  have hDCB_ACB : ∠ D C B = ∠ A C B := angle_onRay_left (OnRay.of_between hCDA) hB_C
  have hACB_ABD : ∠ A C B < ∠ A B D := by
    rw [← hDCB_ACB, hABD_ADB]
    exact hDCB_ADB
  -- therefore the angle ABC is much greater than the angle ACB.
  /- D lies between A and C, so the angle ABD is less than ABC (`angle_lt_of_between_left`). -/
  have hABD_ABC : ∠ A B D < ∠ A B C := angle_lt_of_between_left hABC.acb hADC
  have hACB_ABC : ∠ A C B < ∠ A B C := lt_trans hACB_ABD hABD_ABC
  -- Therefore etc.
  /- The angle ACB is the angle BCA, named from the other arm. -/
  rw [angle_symm hB_C hA_C]
  exact hACB_ABC
  -- Q. E. D.

end Elements.BookI
