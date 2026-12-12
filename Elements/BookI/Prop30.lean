import Elements.Figure.Basics
import Elements.BookI.Prop27
import Elements.BookI.Prop29

/-!
# Book I, Proposition 30

Euclid's text, in Heath's translation: [`heath/I/30.md`](../../heath/I/30.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Euclid's last step, "and they are alternate. Therefore AB is parallel to CD", is
I.27, for which Heath gives no reference here; so this file imports it.
-/

namespace Elements.BookI

open Tacit

/-- "Let the straight line GK fall upon them." Euclid's figure has a straight line
falling on all three. If AB and CD met at a point P, there would be one: take H on
EF, and G on AB on the other side of CD from H, for AB crosses CD at P; then GH
crosses CD at a point K between G and H. It cites no proposition (System E, Pasch 3
and Same side 5, through `exists_point_on_line_same_side`). -/
theorem Prop30.transversal_of_meet {L M N : Line} {P : Point} (hMN : Parallel M N)
    (hLM : L ≠ M) (hPL : OnLine P L) (hPM : OnLine P M) :
    ∃ G K H : Point, OnLine G L ∧ OnLine K M ∧ OnLine H N ∧ Between G K H := by
  obtain ⟨H, hH_N, -⟩ := exists_point_on_line N []
  have hH_M : ¬ OnLine H M := hMN.symm.not_onLine hH_N
  obtain ⟨Q, hHPQ⟩ := produce (fun e => hH_M (e ▸ hPM) : H ≠ P)
  have hQ_M : ¬ OnLine Q M := fun h =>
    hH_M (on_line_of_between (between_symm hHPQ) h hPM)
  obtain ⟨G, hG_L, hGQ⟩ := exists_point_on_line_same_side hPL hPM hLM hQ_M
  obtain ⟨K, hK_M, hGKH⟩ := OppositeSides.exists_between
    ⟨not_on_line_of_same_side hGQ, hH_M, fun hs =>
      pasch3 (between_symm hHPQ) hPM (same_side_trans hGQ hs)⟩
  exact ⟨G, K, H, hG_L, hK_M, hH_N, hGKH⟩

/-- Straight lines parallel to the same straight line are also parallel to one another. -/
theorem Prop30 {A B C D E F : Point} (h₁ : AreParallel A B E F) (h₂ : AreParallel C D E F)
    (hC : ¬ Collinear A B C) :
    AreParallel A B C D := by
  -- Let each of the straight lines AB, CD be parallel to EF;
  obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B h₁.1
  obtain ⟨CD, hC_CD, hD_CD⟩ := Postulate1 C D h₂.1
  obtain ⟨EF, hE_EF, hF_EF⟩ := Postulate1 E F h₁.2.1
  have hAB_EF := h₁.parallel hA_AB hB_AB hE_EF hF_EF
  have hCD_EF := h₂.parallel hC_CD hD_CD hE_EF hF_EF
  -- I say that AB is also parallel to CD.
  /- Parallels are straight lines that do not meet (Def. 23): so let AB and CD meet at
     a point P. They are two straight lines, for C is off AB. -/
  have hAB_CD : AB ≠ CD := fun e => hC ⟨AB, hA_AB, hB_AB, e ▸ hC_CD⟩
  have hparallel : Parallel AB CD := by
    refine Parallel.of_not_meet hA_AB fun P hP_AB hP_CD => ?_
    -- For let the straight line GK fall upon them.
    /- It falls on AB at G, on CD at K and on EF at H (`Prop30.transversal_of_meet`),
       K between G and H. The given points need not stand where Euclid's do, so we
       choose the ends afresh: F on EF off GK; B on AB and D on CD on F's side of
       GK; A and C beyond G and K. -/
    obtain ⟨G, K, H, hG_AB, hK_CD, hH_EF, hGKH⟩ :=
      Prop30.transversal_of_meet hCD_EF hAB_CD hP_AB hP_CD
    obtain ⟨GK, hG_GK, hK_GK, hH_GK⟩ := collinear_of_between hGKH
    obtain ⟨F, hF_EF, hF_GK, -⟩ := exists_point_on_line_off_line
      (fun e => hAB_EF.not_onLine hG_AB (e ▸ hG_GK) : EF ≠ GK) []
    have hF_H : F ≠ H := fun e => hF_GK (e ▸ hH_GK)
    obtain ⟨B, hB_AB, hBF⟩ := exists_point_on_line_same_side hG_AB hG_GK
      (fun e => hAB_EF.not_onLine (e ▸ hH_GK) hH_EF) hF_GK
    obtain ⟨D, hD_CD, hDF⟩ := exists_point_on_line_same_side hK_CD hK_GK
      (fun e => hCD_EF.not_onLine (e ▸ hH_GK) hH_EF) hF_GK
    have hD_K : D ≠ K := fun e => not_on_line_of_same_side hDF (e ▸ hK_GK)
    obtain ⟨A, hBGA⟩ := produce (fun e => not_on_line_of_same_side hBF (e ▸ hG_GK) : B ≠ G)
    obtain ⟨C, hDKC⟩ := produce hD_K
    have hA_AB := on_line_of_between hBGA hB_AB hG_AB
    have hA_G : A ≠ G := ne_of_between (between_symm hBGA)
    -- Then, since the straight line GK has fallen on the parallel straight lines AB, EF,
    have hpar := AreParallel.of_parallel hA_G hF_H.symm hA_AB hG_AB hH_EF hF_EF hAB_EF
    -- the angle AGK is equal to the angle GHF. [I. 29]
    /- They are alternate: B is on F's side of GK, and A beyond G from B. -/
    have hAGK : ∠ A G K = ∠ G H F :=
      (angle_onRay_right (OnRay.of_between hGKH) hA_G).trans (Prop29.alternate hpar
        ((SameSideOf.of_line (ne_of_between_ends hGKH) hG_GK hH_GK hBF).oppositeSidesOf_of_between
          (between_symm hBGA)))
    -- Again, since the straight line GK has fallen on the parallel straight lines EF, CD,
    have hpar' := AreParallel.of_parallel hD_K.symm hF_H.symm hK_CD hD_CD hH_EF hF_EF hCD_EF
    -- the angle GHF is equal to the angle GKD. [I. 29]
    /- The exterior angle GKD and the interior and opposite angle KHF, which is GHF. -/
    have hGHF : ∠ G H F = ∠ G K D :=
      ((Prop29.exterior hpar' (SameSideOf.of_line (ne_of_between (between_symm hGKH)).symm hK_GK hH_GK hDF) hGKH).trans
        (angle_onRay_left (OnRay.of_between (between_symm hGKH)) hF_H)).symm
    -- But the angle AGK was also proved equal to the angle GHF;
    -- therefore the angle AGK is also equal to the angle GKD; [C. N. 1]
    have hequal : ∠ A G K = ∠ G K D := CommonNotion1 hAGK hGHF.symm
    -- and they are alternate.
    have hAD : OppositeSidesOf A D G K :=
      (SameSideOf.of_line (ne_of_between hGKH) hG_GK hK_GK (same_side_trans (same_side_symm hBF)
        (same_side_symm hDF))).oppositeSidesOf_of_between (between_symm hBGA)
    -- Therefore AB is parallel to CD.
    /- And parallels do not meet, though P is on both. -/
    exact ((Prop27 (between_symm hBGA) (between_symm hDKC) hAD hequal).parallel
      hA_AB hB_AB (on_line_of_between hDKC hD_CD hK_CD) hD_CD).not_onLine hP_AB hP_CD
  exact AreParallel.of_parallel h₁.1 h₂.1 hA_AB hB_AB hC_CD hD_CD hparallel
  -- Q. E. D.

end Elements.BookI
