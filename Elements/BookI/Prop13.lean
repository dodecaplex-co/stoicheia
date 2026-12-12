import Elements.Figure.Basics
import Elements.BookI.Prop11

/-!
# Book I, Proposition 13

Euclid's text, in Heath's translation: [`heath/I/13.md`](../../heath/I/13.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Euclid draws one figure, in which AB leans towards C, so that BA falls within
the right angle CBE. If it leans towards D instead, the argument is his with
C and D exchanged; so the Lean makes the argument once, for either way of
naming the two ends of CD, and uses it whichever way AB leans
(`OppositeSidesOf.sameSideOf_or`).
-/

namespace Elements.BookI

open Tacit

/-- If a straight line set up on a straight line make angles, it will make either two right angles
or angles equal to two right angles. -/
theorem Prop13 {A B C D : Point} (hCBD : Between C B D) (hA : ¬ Collinear C D A) :
    ∠ C B A + ∠ A B D = ∟ + ∟ := by
  -- For let any straight line AB set up on the straight line CD make the angles CBA, ABD;
  /- The straight line CD, with B on it between C and D, and A off it. -/
  have hCB : C ≠ B := ne_of_between hCBD
  have hDB : D ≠ B := ne_of_between (between_symm hCBD)
  have hCD : C ≠ D := ne_of_between_ends hCBD
  obtain ⟨CD, hC_CD, hD_CD⟩ := Postulate1 C D hCD
  have hB_CD : OnLine B CD := on_line_of_between_ends hCBD hC_CD hD_CD
  have hA_CD : ¬ OnLine A CD := fun h => hA ⟨CD, hC_CD, hD_CD, h⟩
  have hAB : A ≠ B := fun e => hA_CD (e ▸ hB_CD)
  -- I say that the angles CBA, ABD are either two right angles or equal to two right angles.
  /- "Two right angles": each of them is right. "Equal to two right angles": together
     they make two. Our Postulate 4 makes every right angle the one `∟`, as in I.11, so
     the first is a case of the second, and the statement asks only for the second. -/
  -- Now, if the angle CBA is equal to the angle ABD,
  by_cases heq : ∠ C B A = ∠ A B D
  -- they are two right angles. [Def. 10]
  /- Definition I.10 says each is right, for they are adjacent angles (A is off the
     straight line CD); each is then `∟` (Post. 4, as in I.11). -/
  · have hCBA : ∠ C B A = ∟ :=
      Postulate4 ⟨D, hCBD, Triangle.of_line hC_CD hB_CD hCB hA_CD, heq⟩
    have hABD : ∠ A B D = ∟ := heq.symm.trans hCBA
    rw [hCBA, hABD]
  -- But, if not, let BE be drawn from the point B at right angles to CD; [I. 11]
  /- I.11's construction draws BE on whichever side of CD we ask; we ask for A's side. -/
  obtain ⟨E, hEA, hperp⟩ := Prop11.construction (A := C) (B := D) (C := B) (Q := A) hCD
    ⟨CD, hC_CD, hD_CD, hB_CD⟩ hA
  have hEB : E ≠ B := fun e => hEA.triangle.off_line hC_CD hD_CD (e ▸ hB_CD)
  -- therefore the angles CBE, EBD are two right angles.
  have hCBE : ∠ C B E = ∟ := hperp C ⟨CD, hC_CD, hD_CD, hC_CD⟩ hCB
  have hDBE : ∠ D B E = ∟ := hperp D ⟨CD, hC_CD, hD_CD, hD_CD⟩ hDB
  have hEBD : ∠ E B D = ∟ := (angle_symm hEB hDB).trans hDBE
  have hEBC : ∠ E B C = ∟ := (angle_symm hEB hCB).trans hCBE
  /- In Euclid's figure BA falls within the angle CBE: A is on E's side of BC, and on
     C's side of BE. If A is on D's side of BE instead, the figure is Euclid's with C
     and D exchanged (`OppositeSidesOf.sameSideOf_or`), so we give his argument for either naming of
     the ends of CD, and use it below. A is on E's side of CD, as I.11 put it, and so
     of BC and of BD, which are the same straight line. -/
  have hAE_BC : SameSideOf A E B C :=
    hEA.symm.of_collinear ⟨CD, hC_CD, hD_CD, hB_CD⟩ ⟨CD, hC_CD, hD_CD, hC_CD⟩ hCB.symm
  have hAE_BD : SameSideOf A E B D :=
    hEA.symm.of_collinear ⟨CD, hC_CD, hD_CD, hB_CD⟩ ⟨CD, hC_CD, hD_CD, hD_CD⟩ hDB.symm
  have two_right : ∀ {C D : Point}, Between C B D → ∠ C B E = ∟ → ∠ E B D = ∟ →
      SameSideOf A E B C → SameSideOf A C B E → ∠ D B A + ∠ A B C = ∟ + ∟ := by
    intro C D hCBD hCBE hEBD hAE hAC
    have hCB : C ≠ B := ne_of_between hCBD
    have hDB : D ≠ B := ne_of_between (between_symm hCBD)
    -- Then, since the angle CBE is equal to the two angles CBA, ABE,
    /- BA falls within the angle CBE. -/
    have hCBE_sum : ∠ C B E = ∠ C B A + ∠ A B E := angle_add_of_within hAE hAC
    -- let the angle EBD be added to each;
    -- therefore the angles CBE, EBD are equal to the three angles CBA, ABE, EBD. [C. N. 2]
    have hthree : ∠ C B E + ∠ E B D = ∠ C B A + ∠ A B E + ∠ E B D :=
      CommonNotion2 hCBE_sum rfl
    -- Again, since the angle DBA is equal to the two angles DBE, EBA,
    /- And so BE falls within the angle DBA (`SameSideOf.within_adjacent`). -/
    obtain ⟨hEA', hED⟩ := SameSideOf.within_adjacent hCBD hAE hAC
    have hDBA_sum : ∠ D B A = ∠ D B E + ∠ E B A := angle_add_of_within hEA' hED
    -- let the angle ABC be added to each;
    -- therefore the angles DBA, ABC are equal to the three angles DBE, EBA, ABC. [C. N. 2]
    have hthree' : ∠ D B A + ∠ A B C = ∠ D B E + ∠ E B A + ∠ A B C :=
      CommonNotion2 hDBA_sum rfl
    -- But the angles CBE, EBD were also proved equal to the same three angles;
    /- The same three, named from the other end and added in the other order: the
       angle CBA is the angle ABC (System E, Metric 4), and neither the order of adding
       nor its grouping matters (two tacit rules of magnitude). -/
    have hsame : ∠ C B E + ∠ E B D = ∠ D B E + ∠ E B A + ∠ A B C := by
      rw [hthree, angle_symm hCB hAB, angle_symm hAB hEB, angle_symm hEB hDB,
        add_comm (∠ A B C + ∠ E B A), add_comm (∠ A B C), ← add_assoc]
    -- and things which are equal to the same thing are also equal to one another; [C. N. 1]
    -- therefore the angles CBE, EBD are also equal to the angles DBA, ABC.
    have hequal : ∠ C B E + ∠ E B D = ∠ D B A + ∠ A B C := CommonNotion1 hsame hthree'
    -- But the angles CBE, EBD are two right angles;
    have hright : ∠ C B E + ∠ E B D = ∟ + ∟ := by rw [hCBE, hEBD]
    -- therefore the angles DBA, ABC are also equal to two right angles.
    exact hequal.symm.trans hright
  -- Therefore etc.
  have hBEA : Triangle B E A := fun hcol => by
    have hA_ray : OnRay A B E := OnRay.of_sameSideOf hAE_BC hcol hAB
    exact heq (by rw [angle_onRay_right hA_ray hCB, angle_onRay_left hA_ray hDB, hCBE, hEBD])
  rcases (OppositeSidesOf.of_between hAE_BC.symm.triangle.cab hCBD).swap.sameSideOf_or
      hBEA with hAC | hAD
  · /- This is Euclid's figure. -/
    rw [angle_symm hCB hAB, angle_symm hAB hDB, add_comm (∠ A B C)]
    exact two_right hCBD hCBE hEBD hAE_BC hAC
  · /- This is Euclid's figure with C and D exchanged. -/
    exact two_right (between_symm hCBD) hDBE hEBC hAE_BD hAD
  -- Q. E. D.

end Elements.BookI
