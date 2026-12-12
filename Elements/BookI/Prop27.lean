import Elements.Figure.Basics
import Elements.BookI.Prop16

/-!
# Book I, Proposition 27

Euclid's text, in Heath's translation: [`heath/I/27.md`](../../heath/I/27.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out, but for the productions of AB and CD, which the Lean leaves out.

Euclid proves that AB and CD do not meet in the direction of B, D, and then
says "similarly" for the direction of A, C. The Lean takes the two rays from E,
towards B and towards A, and uses I.16 in each case. The opposite sides of EF
put the meeting point on the corresponding ray from F, towards D or towards C.
-/

namespace Elements.BookI

open Tacit

/-- If a straight line falling on two straight lines make the alternate angles equal to one another,
the straight lines will be parallel to one another. -/
theorem Prop27 {A B C D E F : Point} (hAEB : Between A E B) (hCFD : Between C F D)
    (hAD : OppositeSidesOf A D E F) (h : ∠ A E F = ∠ E F D) :
    AreParallel A B C D := by
  -- For let the straight line EF falling on the two straight lines AB, CD make the alternate
  -- angles AEF, EFD equal to one another;
  /- AB and CD are whole straight lines, with E on AB and F on CD. -/
  obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B (ne_of_between_ends hAEB)
  obtain ⟨CD, hC_CD, hD_CD⟩ := Postulate1 C D (ne_of_between_ends hCFD)
  have hF_CD : OnLine F CD := on_line_of_between_ends hCFD hC_CD hD_CD
  -- I say that AB is parallel to CD.
  -- For, if not, AB, CD when produced will meet either in the direction of B, D or towards A,
  -- C.
  /- A common point cannot be E, which is off CD. It lies on one of the two
     rays from E; the sides of EF then give its direction from F. Euclid argues
     the B, D direction and then says "similarly" for A, C, so we give the
     direction argument once and apply it to both rays. -/
  have dir_of_meet : ∀ G : Point, OnLine G AB → OnLine G CD → OnRay G E B ∨ OnRay G E A := by
    intro G hG_AB hG_CD
    have hGE : G ≠ E := fun e =>
      hAD.symm.triangle.bca.off_line hF_CD hD_CD (e ▸ hG_CD)
    exact (OnRay.cases_of_between hAEB hA_AB hB_AB hG_AB hGE).symm
  have not_meet_dir : ∀ {A B C D E F G : Point} {AB CD : Line},
      Between A E B → Between C F D → OppositeSidesOf A D E F → ∠ A E F = ∠ E F D →
      OnLine C CD → OnLine D CD →
      OnLine G AB → OnLine G CD → OnRay G E B → False := by
    intro A B C D E F G AB CD hAEB hCFD hAD h hC_CD hD_CD hG_AB hG_CD hGB
    have hF_CD : OnLine F CD := on_line_of_between_ends hCFD hC_CD hD_CD
    -- Let them be produced and meet, in the direction of B, D, at G.
    /- The Lean leaves out the productions of AB beyond B and CD beyond D: no step
       below uses them. G is the meeting point supposed. -/
    have hAEG : Between A E G := hGB.between hAEB
    have hGD : SameSideOf G D E F := hAD.sameSideOf_of_between hAEG
    -- Then, in the triangle GEF,
    have hGEF : Triangle G E F := hGD.triangle.cab
    /- G lies on CD on D's side of EF, hence on the ray FD. -/
    have hG_FD : OnRay G F D :=
      OnRay.of_sameSideOf hGD.swap ⟨CD, hF_CD, hD_CD, hG_CD⟩ hGEF.ne₁₃
    -- the exterior angle AEF is equal to the interior and opposite angle EFG:
    have hAEF_EFG : ∠ A E F = ∠ E F G :=
      h.trans (angle_onRay_right hG_FD hAD.1).symm
    -- which is impossible. [I. 16]
    have hGFE_FEA : ∠ G F E < ∠ F E A := (Prop16 hGEF.cab (between_symm hAEG)).2
    rw [angle_symm hGEF.ne₁₃ hAD.1,
      angle_symm hAD.1.symm (ne_of_between hAEB), hAEF_EFG] at hGFE_FEA
  -- Therefore AB, CD when produced will not meet in the direction of B, D.
    exact lt_irrefl _ hGFE_FEA
  -- Similarly it can be proved that neither will they meet towards A, C.
  /- For the A, C direction, G lies on EA and FC, so the same argument applies
     with (D, C, B, A, F, E) in place of (A, B, C, D, E, F). -/
  have not_meet : ∀ G : Point, OnLine G AB → ¬ OnLine G CD := by
    intro G hG_AB hG_CD
    rcases dir_of_meet G hG_AB hG_CD with hGB | hGA
    · exact not_meet_dir hAEB hCFD hAD h hC_CD hD_CD hG_AB hG_CD hGB
    · have hCA : SameSideOf C A F E :=
        hAD.symm.swap.sameSideOf_of_between (between_symm hCFD)
      have hGC : SameSideOf G C E F := SameSideOf.of_onRay hGA hCA.symm.swap
      have hG_FC : OnRay G F C :=
        OnRay.of_sameSideOf hGC.swap ⟨CD, hF_CD, hC_CD, hG_CD⟩ hGC.triangle.cab.ne₁₃
      exact not_meet_dir (between_symm hCFD) (between_symm hAEB) hAD.symm.swap
        (by rw [angle_symm (ne_of_between (between_symm hCFD)) hAD.1, ← h,
          angle_symm (ne_of_between hAEB) hAD.1.symm])
        hB_AB hA_AB hG_CD hG_AB hG_FC
  -- But straight lines which do not meet in either direction are parallel; [Def. 23]
  -- therefore AB is parallel to CD.
  exact AreParallel.of_not_meet (ne_of_between_ends hAEB) (ne_of_between_ends hCFD)
    hA_AB hB_AB hC_CD hD_CD not_meet
  -- Therefore etc.
  -- Q. E. D.

/-- I.27 said of any straight line falling on two straight lines: if the
straight line GH falls on the straight lines PG, HQ with P and Q on opposite
sides of GH, and the alternate angles PGH, GHQ are equal, then PG is parallel
to HQ. Produce PG beyond G and QH beyond H [Post. 2] to make I.27's figure,
and I.27 does the rest. [I. 27] -/
theorem Prop27.alternate {P G H Q : Point} (hPQ : OppositeSidesOf P Q G H)
    (h : ∠ P G H = ∠ G H Q) : AreParallel P G H Q := by
  have hPG : P ≠ G := hPQ.triangle.ne₁₃.symm
  have hHQ : H ≠ Q := hPQ.symm.triangle.ne₂₃
  obtain ⟨B, hPGB⟩ := produce hPG
  obtain ⟨C, hQHC⟩ := produce hHQ.symm
  have h27 : AreParallel P B C Q := Prop27 hPGB (between_symm hQHC) hPQ h
  obtain ⟨L, hP_L, hG_L⟩ := Postulate1 P G hPG
  obtain ⟨M, hH_M, hQ_M⟩ := Postulate1 H Q hHQ
  exact AreParallel.of_parallel hPG hHQ hP_L hG_L hH_M hQ_M
    (h27.parallel hP_L (on_line_of_between hPGB hP_L hG_L)
      (on_line_of_between hQHC hQ_M hH_M) hQ_M)

end Elements.BookI
