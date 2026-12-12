import Elements.Figure.Basics
import Elements.BookI.Prop01
import Elements.BookI.Prop03
import Elements.BookI.Prop05
import Elements.BookI.Helpers
import Elements.BookI.Prop07
import Elements.BookI.Prop08

/-!
# Book I, Proposition 9

Euclid's text, in Heath's translation: [`heath/I/09.md`](../../heath/I/09.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

"Bisected by the straight line AF" says two things: AF falls within the angle
BAC (F is on C's side of AB and on B's side of AC), and it cuts the
angle into two equal angles BAF, FAC. I.10 needs the first: it is what makes
the bisector of the angle ACB meet AB between A and B (`crossbar` in
Book Zero).

For AF to fall within the angle whatever the angle, the equilateral triangle on
DE is put on the side of DE away from A, which Euclid leaves "to be inferred
from his figure" (Heath, vol. 1, p. 264); I.1's construction lets us choose the side.

Even then, Euclid reads off his figure that F falls within the angle BAC.
Proclus imagined an objector who doubted it, and answered him with the second
part of I.5 (Heath, vol. 1, p. 265). The lemmas before the theorem answer the
same objector in Lean: `Prop9.crossing` finds where AF crosses DE, between
D and E, and Book Zero's `SameSideOf.of_between_line` reads off the sides of AB and AC from there. Where F
would fall on an arm we answer with Proclus' two parts of I.5 (`Prop9.not_on_arm`),
closing our own way; where it would fall outside the angle, by I.7, our own argument.
-/

namespace Elements.BookI

open Tacit

/-! ## What Euclid reads off the figure -/

/-- Proclus' objector has a first case: F might fall on AB itself, beyond D. Proclus
answers him with the second part of I.5 (Heath, vol. 1, p. 265). Since FD is equal
to FE, the angle FDE is equal to the angle FED [I. 5]. Since AD is equal to
AE, the angles EDF, DEC under the base of the triangle ADE are equal [I. 5].
So DEF is equal to DEC, with F and C on one side of DE, and F lies on EC
(`onRay_of_angle_eq`), that is, on AC, though AB and AC meet only at A. This close
is ours: Proclus finds the angle CED greater than FDE and equal to it. -/
theorem Prop9.not_on_arm {A B C D E F : Point} (hBAC : Triangle B A C) (hADB : Between A D B)
    (hAEC : Between A E C) (hAD_AE : ‖A D‖ = ‖A E‖) (hFD_FE : ‖F D‖ = ‖F E‖)
    (hF : OppositeSidesOf F A D E) : ¬ Between A D F := by
  intro hADF
  have hDE : D ≠ E := hF.1
  have hADE : Triangle A D E := hF.symm.triangle.cab
  have hFDE : Triangle F D E := hF.triangle.cab
  /- Since FD is equal to FE, the angle FDE is equal to the angle FED. [I. 5] -/
  have hbase : ∠ F D E = ∠ F E D := Prop5.base hFDE hFD_FE
  /- Since AD is equal to AE, and AD, AE are produced to F, C, the angles
     EDF, DEC under the base are equal. [I. 5] -/
  have hunder : ∠ E D F = ∠ D E C := (Prop5 hADE hAD_AE).2 hADF hAEC
  /- C, beyond E from A, is on the other side of DE from A (Pasch 3,
     `OppositeSidesOf.of_between`), as F is; so C and F are on the same side of DE,
     and F, making the same angle with ED as C does, is on EC (`onRay_of_angle_eq`). -/
  have hCF : SameSideOf C F E D :=
    ((OppositeSidesOf.of_between hADE.bca hAEC).sameSideOf hF.symm).swap
  have hray : OnRay C E F := onRay_of_angle_eq hCF (hunder.symm.trans
    ((angle_symm hDE.symm hFDE.ne₁₂).trans (hbase.trans (angle_symm hFDE.ne₁₃ hDE))))
  /- So F is on AC; and D, between A and F, and B, beyond D, are on it too: but
     BAC is a triangle. -/
  obtain ⟨AC, hA_AC, hC_AC⟩ := Postulate1 A C hBAC.ne₂₃
  have hF_AC : OnLine F AC :=
    hray.symm.onLine (on_line_of_between_ends hAEC hA_AC hC_AC) hC_AC
  have hD_AC : OnLine D AC := on_line_of_between_ends hADF hA_AC hF_AC
  exact hBAC ⟨AC, on_line_of_between hADB hA_AC hD_AC, hA_AC, hC_AC⟩

/-- Where does the straight line AF cross DE? Since F is on the other side of DE
from A, the straight line AF crosses DE at a point M (Intersection 1, Pasch
4). And M falls between D and E. It is not D or E: that is Proclus' first
case, `Prop9.not_on_arm`. Nor is it beyond D or beyond E: then D and E would
be on the same side of AF, and I.7 would make them one point, since AD is equal
to AE and FD to FE. -/
theorem Prop9.crossing {A B C D E F : Point} (hBAC : Triangle B A C) (hADB : Between A D B)
    (hAEC : Between A E C) (hAD_AE : ‖A D‖ = ‖A E‖) (hFD_FE : ‖F D‖ = ‖F E‖)
    (hF : OppositeSidesOf F A D E) : ∃ M : Point, Between A M F ∧ Between D M E := by
  have hDE : D ≠ E := hF.1
  obtain ⟨L, hD_L, hE_L⟩ := Postulate1 D E hDE
  have hFA : OppositeSides F A L := hF.2 L hD_L hE_L
  /- F and A are on opposite sides of DE, so AF crosses it, at M
     (`OppositeSides.exists_between`). -/
  obtain ⟨M, hM_L, hFMA⟩ := hFA.exists_between
  have hAMF : Between A M F := between_symm hFMA
  refine ⟨M, hAMF, ?_⟩
  /- M is not D, nor E: Proclus' first case, on either arm. -/
  have hDM : D ≠ M := fun h =>
    Prop9.not_on_arm hBAC hADB hAEC hAD_AE hFD_FE hF (h ▸ hAMF)
  have hME : M ≠ E := fun h =>
    Prop9.not_on_arm hBAC.cba hAEC hADB hAD_AE.symm hFD_FE.symm hF.swap (h ▸ hAMF)
  /- D and E are not on the same side of AF, or I.7 would make them one point. -/
  have hAF : A ≠ F := ne_of_between_ends hAMF
  obtain ⟨N, hA_N, hF_N⟩ := Postulate1 A F hAF
  have hM_N : OnLine M N := on_line_of_between_ends hAMF hA_N hF_N
  have hLN : L ≠ N := fun e => hFA.1 (e ▸ hF_N)
  have hD_N : ¬ OnLine D N := fun hD => hLN (line_unique hDM hD_L hM_L hD hM_N)
  have hE_N : ¬ OnLine E N := fun hE => hLN (line_unique hME.symm hE_L hM_L hE hM_N)
  have hI7 : ¬ SameSide D E N := fun hs =>
    hDE (Prop7 (SameSideOf.of_line hAF hA_N hF_N hs)
      (by rw [len_symm D A, hAD_AE, len_symm A E]) (by rw [len_symm D F, hFD_FE, len_symm F E]))
  rcases between_cases hDM hME hDE hD_L hM_L hE_L with h | h | h
  · exact h
  · exact absurd (pasch2 h hM_N hD_N) hI7
  · exact absurd (same_side_symm (pasch2 (between_symm h) hM_N hE_N)) hI7

/-- To bisect a given rectilineal angle. -/
theorem Prop9 {A B C : Point} (hBAC : Triangle B A C) :
    ∃ F : Point, SameSideOf F C A B ∧ SameSideOf F B A C ∧
      ∠ B A F = ∠ F A C ∧ ∠ B A F + ∠ F A C = ∠ B A C := by
  -- Let the angle BAC be the given rectilineal angle.
  have hAB : A ≠ B := hBAC.ne₁₂.symm
  have hAC : A ≠ C := hBAC.ne₂₃
  obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B hAB
  obtain ⟨AC, hA_AC, hC_AC⟩ := Postulate1 A C hAC
  -- It is then required to bisect it.
  -- Let a point D be taken at random on AB;
  /- At random, but not too far out, since AD is about to be cut off from AC: D is
     taken nearer to A than C is (`exists_between_nearer` in Book Zero, with a
     circle about A through C). -/
  have hAA_AC : ‖A A‖ < ‖A C‖ := by
    rw [len_self]
    exact len_pos hAC
  obtain ⟨D, hADB, hAD_AC⟩ := exists_between_nearer hAB (Or.inl rfl) hAA_AC
  have hAD : A ≠ D := ne_of_between hADB
  have hD_AB : OnLine D AB := on_line_of_between_ends hADB hA_AB hB_AB
  -- let AE be cut off from AC equal to AD; [I. 3]
  obtain ⟨E, hAEC, hAE_AD⟩ := Prop3 hAD hAD_AC
  have hAE : A ≠ E := ne_of_between hAEC
  have hE_AC : OnLine E AC := on_line_of_between_ends hAEC hA_AC hC_AC
  -- let DE be joined, and on DE let the equilateral triangle DEF be constructed;
  /- ADE is a triangle (`Triangle.of_between_left`), and DE is joined by Postulate 1, as
     Euclid joins it. The equilateral triangle goes on the side of DE away from A, which
     Euclid leaves to his figure: we take a point Q on that side (System E, Points 6) and
     ask I.1's construction for Q's side. -/
  have hADE : Triangle A D E := ((hBAC.bac.of_between_left hADB).acb.of_between_left hAEC).acb
  have hDE : D ≠ E := hADE.ne₂₃
  obtain ⟨DE, hD_DE, hE_DE⟩ := Postulate1 D E hDE
  obtain ⟨Q, hQ_DE, -⟩ := exists_point_opposite_side (hADE.bca.off_line hD_DE hE_DE) []
  have hQA : OppositeSidesOf Q A D E := OppositeSidesOf.of_line hDE hD_DE hE_DE hQ_DE
  obtain ⟨F, ⟨-, -, hEF_FD⟩, hside⟩ := Prop1.construction D E hDE Q
  have hFA : OppositeSidesOf F A D E := (hside hQA.triangle).trans_opposite hQA
  -- let AF be joined.
  /- Joined, AF falls within the angle BAC. That is Proclus' objector answered: AF
     crosses DE between D and E (`Prop9.crossing`, by I.5 and I.7), and from there F is
     on C's side of AB and on B's side of AC (`SameSideOf.of_between_line`). F, being off
     AB, is not A, and AF is joined by Postulate 1, as Euclid joins it. -/
  have hFD_FE : ‖F D‖ = ‖F E‖ := hEF_FD.symm.trans (len_symm E F)
  obtain ⟨M, hAMF, hDME⟩ := Prop9.crossing hBAC hADB hAEC hAE_AD.symm hFD_FE hFA
  have hFC : SameSideOf F C A B := SameSideOf.of_onRay (OnRay.of_beyond hAMF)
    (SameSideOf.of_between_line ⟨AB, hA_AB, hB_AB, hD_AB⟩
      (SameSideOf.of_onRay (OnRay.of_between hAEC) (sameSideOf_self hBAC.bac)) hDME)
  have hFB : SameSideOf F B A C := SameSideOf.of_onRay (OnRay.of_beyond hAMF)
    (SameSideOf.of_between_line ⟨AC, hA_AC, hC_AC, hE_AC⟩
      (SameSideOf.of_onRay (OnRay.of_between hADB) (sameSideOf_self hBAC.bac.acb)) (between_symm hDME))
  have hAF : A ≠ F := hFC.triangle.ne₁₃
  obtain ⟨AF, hA_AF, hF_AF⟩ := Postulate1 A F hAF
  -- I say that the angle BAC has been bisected by the straight line AF.
  -- For, since AD is equal to AE,
  have hAD_AE : ‖A D‖ = ‖A E‖ := hAE_AD.symm
  -- and AF is common,
  have hAF_AF : ‖A F‖ = ‖A F‖ := rfl
  -- the two sides DA, AF are equal to the two sides EA, AF respectively.
  -- And the base DF is equal to the base EF;
  have hDF_EF : ‖D F‖ = ‖E F‖ := (len_symm D F).trans hEF_FD.symm
  -- therefore the angle DAF is equal to the angle EAF. [I. 8]
  /- D and E lie off the joined line AF, so ADF and AEF are triangles. -/
  have hADF : Triangle A D F := (Triangle.of_line hA_AF hF_AF hAF fun hD =>
    hFC.triangle.off_line hA_AB hB_AB (line_unique hAD hA_AF hD hA_AB hD_AB ▸ hF_AF)).acb
  have hAEF : Triangle A E F := (Triangle.of_line hA_AF hF_AF hAF fun hE =>
    hFB.triangle.off_line hA_AC hC_AC (line_unique hAE hA_AF hE hA_AC hE_AC ▸ hF_AF)).acb
  have hDAF_EAF : ∠ D A F = ∠ E A F := Prop8 hADF hAEF hAD_AE hAF_AF hDF_EF
  -- Therefore the given rectilineal angle BAC has been bisected by the straight line AF.
  /- The angle DAF is the angle BAF, since D lies on AB, and the angle EAF is the angle
     CAF, that is, FAC, since E lies on AC (an angle depends only on its rays). And
     since F lies within the angle BAC, that angle is made up of BAF and FAC
     (`angle_add_of_within`). -/
  have hbisect : ∠ B A F = ∠ F A C := by
    rw [← angle_onRay_left (OnRay.of_between hADB) hAF.symm, hDAF_EAF,
      angle_onRay_left (OnRay.of_between hAEC) hAF.symm, angle_symm hAC.symm hAF.symm]
  have hwhole : ∠ B A C = ∠ B A F + ∠ F A C := angle_add_of_within hFC hFB
  exact ⟨F, hFC, hFB, hbisect, hwhole.symm⟩
  -- Q. E. F.

end Elements.BookI
