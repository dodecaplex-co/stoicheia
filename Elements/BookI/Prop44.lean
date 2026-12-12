import Elements.Figure.Basics
import Elements.BookI.Prop02
import Elements.BookI.Prop04
import Elements.BookI.Prop15
import Elements.BookI.Prop23
import Elements.BookI.Prop29
import Elements.BookI.Prop30
import Elements.BookI.Prop31
import Elements.BookI.Prop34
import Elements.BookI.Prop42
import Elements.BookI.Prop43
import Elements.BookI.HelpersParallels

/-!
# Book I, Proposition 44

Euclid's text, in Heath's translation: [`heath/I/44.md`](../../heath/I/44.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

"Let it be placed so that BE is in a straight line with AB": Euclid moves the
parallelogram I.42 has made. Our superposition rule, which only I.4 and I.8 call on,
lays a triangle down only in thought and hands back no point, so `Prop44.place`
constructs an equal parallelogram where Euclid puts his, and the proof cites it at
that sentence.
-/

namespace Elements.BookI

open Tacit

/-- "Let it be placed so that BE is in a straight line with AB." Euclid moves the
parallelogram made by I.42 into place as if picking it up, and gives no means for the moving; we
build an equal parallelogram where Euclid puts his. Given the parallelogram PQRS,
with its angle RQP, and a straight line AB: produce AB to E, and cut off BE equal to QR as
I.3 does, QR placed at B [I. 2] and a circle about B [Post. 3]; at B on BE construct the angle
EBG equal to the angle RQP, on the side of X [I. 23], with BG equal to QP, cut off the same way;
through G and E draw parallels to BE and BG [I. 31], meeting at F
(`Prop30.meet`). Then BEFG is a parallelogram, and, measured by its diameter GE, it is
equal to PQRS, for each is double a triangle [I. 34], and the triangles GBE and PQR
are equal [I. 4]. -/
theorem Prop44.place {A B X P Q R S : Point} (hAB : A ≠ B) (hX : ¬ Collinear A B X)
    (h : Parallelogram P Q R S) :
    ∃ E F G : Point, Between A B E ∧ SameSideOf G X A B ∧ Parallelogram B E F G ∧
      ∠ E B G = ∠ R Q P ∧ quadArea G B E F = quadArea P Q R S := by
  have hPQR : Triangle P Q R := h.triangle
  obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B hAB
  /- We produce AB to E, with BE equal to QR. -/
  obtain ⟨E₁, hABE₁⟩ := produce hAB
  obtain ⟨K₁, hBK₁⟩ := Prop2 B Q R hPQR.ne₂₃
  obtain ⟨E, hE, hBE⟩ := OnRay.exists_len_eq (ne_of_len_eq hBK₁ hPQR.ne₂₃)
    (ne_of_between (between_symm hABE₁)).symm
  have hABE : Between A B E := hE.between hABE₁
  have hBE_QR : ‖B E‖ = ‖Q R‖ := hBE.trans hBK₁
  have hE_AB : OnLine E AB := on_line_of_between hABE hA_AB hB_AB
  have hBE_ne : B ≠ E := (ne_of_between (between_symm hABE)).symm
  /- At B on BE, the angle EBG equal to the angle RQP, on X's side, with BG
     equal to QP. -/
  have hX' : ¬ Collinear B E X := Triangle.of_between_beyond hX hABE
  obtain ⟨G₁, E₂, hE₂, hG₁, hang⟩ := Prop23 hBE_ne hPQR.cba hX'
  obtain ⟨K₂, hBK₂⟩ := Prop2 B Q P hPQR.ne₁₂.symm
  obtain ⟨G, hG, hBG⟩ :=
    OnRay.exists_len_eq (ne_of_len_eq hBK₂ hPQR.ne₁₂.symm) hG₁.triangle.ne₁₃
  have hBG_QP : ‖B G‖ = ‖Q P‖ := hBG.trans hBK₂
  have hGX : SameSideOf G X B E := SameSideOf.of_onRay hG hG₁
  have hEBG : ∠ E B G = ∠ R Q P :=
    (angle_eq_of_onRay hE₂.symm hG).trans ((angle_symm hE₂.2.1 hG₁.triangle.ne₁₃.symm).trans hang)
  have hBEG : Triangle B E G := hGX.triangle
  /- Through G a parallel to BE, through E a parallel to BG, meeting at F. -/
  obtain ⟨ℓ₁, hG_ℓ₁, hℓ₁⟩ := Prop31.line (hBEG.off_line hB_AB hE_AB)
  obtain ⟨F, -, hGBEF⟩ := Prop31.parallelogram hℓ₁ hG_ℓ₁ hB_AB hE_AB hBE_ne
  have hBEFG : Parallelogram B E F G := hGBEF.rotate
  /- Each parallelogram is double a triangle, and the triangles are equal. -/
  have hGBE : ∠ G B E = ∠ P Q R := by
    rw [angle_symm hBEG.ne₁₃.symm hBE_ne.symm, hEBG, angle_symm hPQR.ne₂₃.symm hPQR.ne₁₂]
  have htri : △ B G E = △ Q P R := (Prop4 hBEG.acb hPQR.bac hBG_QP hBE_QR hGBE).2.1
  refine ⟨E, F, G, hABE, ?_, hBEFG, hEBG, ?_⟩
  · exact SameSideOf.of_line hAB hA_AB hB_AB (hGX.sameSide hB_AB hE_AB)
  · rw [Prop34.bisect hBEFG.rotate.rotate.rotate, Prop34.bisect h, area_bac G B E, htri,
      ← area_bac P Q R]

/-- To a given straight line to apply, in a given rectilineal angle, a parallelogram equal to a
given triangle. -/
theorem Prop44 {A B C₁ C₂ C₃ D₁ D D₂ P : Point} (hAB : A ≠ B) (hC : Triangle C₁ C₂ C₃)
    (hD : Triangle D₁ D D₂) (hP : ¬ Collinear A B P) :
    ∃ L M : Point, SameSideOf M P A B ∧ Parallelogram A B M L ∧
      ∠ A B M = ∠ D₁ D D₂ ∧ quadArea A B M L = △ C₁ C₂ C₃ := by
  -- Let AB be the given straight line, C the given triangle and D the given rectilineal angle;
  -- thus it is required to apply to the given straight line AB, in an angle equal to the angle
  -- D, a parallelogram equal to the given triangle C.
  obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B hAB
  -- Let the parallelogram BEFG be constructed equal to the triangle C, in the angle EBG which
  -- is equal to D [I. 42];
  obtain ⟨E₀, F₀, G₀, -, -, h42, hang42, harea42⟩ := Prop42 hC hD
  -- let it be placed so that BE is in a straight line with AB;
  /- G goes on the side away from P, so that the complement will stand on P's side. -/
  obtain ⟨X, hXP, -⟩ := exists_oppositeSidesOf (show Triangle A B P from hP) []
  obtain ⟨E, F, G, hABE, hGX, hBEFG, hEBG, harea⟩ := Prop44.place hAB hXP.triangle h42
  have hE_AB : OnLine E AB := on_line_of_between hABE hA_AB hB_AB
  have hBE : B ≠ E := (ne_of_between (between_symm hABE)).symm
  have hBG : B ≠ G := hBEFG.2.2.1.symm
  obtain ⟨BG, hB_BG, hG_BG, -⟩ := hBEFG.rotate.rotate.rotate.triangle.bac.side_line
  obtain ⟨EF, hE_EF, hF_EF, -⟩ := hBEFG.rotate.triangle.side_line
  obtain ⟨FG, hF_FG, hG_FG, -⟩ := hBEFG.rotate.rotate.triangle.side_line
  have hAB_FG : Parallel AB FG := hBEFG.1.parallel hB_AB hE_AB hF_FG hG_FG
  have hEF_BG : Parallel EF BG := hBEFG.2.parallel hE_EF hF_EF hG_BG hB_BG
  have hG_AB : ¬ OnLine G AB := hAB_FG.symm.not_onLine hG_FG
  have produced_between : ∀ {L₁ L L₃ N : Line} {A B C A' B' C' C₁ : Point},
      Parallel L₁ L → Parallel L₃ L → OnLine A L₁ → OnLine B L → OnLine C L₃ →
      Between A B C → OnLine A' L₁ → OnLine B' L → OnLine C' L₃ →
      OnLine B' N → OnLine C' N → OnLine C₁ N → Between A' B' C₁ →
      Between A' B' C' := by
    intro L₁ L L₃ N A B C A' B' C' C₁ h₁ h₃ hA hB hC hABC hA' hB' hC' hB'N hC'N hC₁N hprod
    have hA'L : ¬ OnLine A' L := h₁.not_onLine hA'
    have hC'L : ¬ OnLine C' L := h₃.not_onLine hC'
    have hC₁L : ¬ OnLine C₁ L := fun h => hA'L (on_line_of_between (between_symm hprod) h hB')
    have hA'C' : ¬ SameSide A' C' L := fun hs =>
      pasch3 hABC hB (same_side_trans (same_side_symm (same_side_trans (h₁.sameSide hA' hA) hs))
        (h₃.sameSide hC' hC))
    have hCC₁ : SameSide C' C₁ L :=
      same_side_of_opposite_sides ⟨hA'L, hC'L, hA'C'⟩ ⟨hA'L, hC₁L, pasch3 hprod hB'⟩
    have hray : OnRay C' B' C₁ :=
      ⟨fun e => hC₁L (e ▸ hB'), fun e => hC'L (e ▸ hB'), ⟨N, hB'N, hC₁N, hC'N⟩,
        fun hb => pasch3 hb hB' hCC₁⟩
    exact hray.between hprod
  -- let FG be drawn through to H, and let AH be drawn through A parallel to either BG or EF.
  -- [I. 31]
  /- Postulate 2 produces FG beyond G; H is taken below where it meets AH, and the
     produced point names the ray on which H lies (`OnRay.between`). -/
  obtain ⟨H₁, hH₁_FG, hFGH₁, -⟩ := Postulate2 hF_FG hG_FG hBEFG.1.2.1 []
  have hA_BG : ¬ OnLine A BG := fun h =>
    hG_AB ((line_unique hAB.symm hB_BG h hB_AB hA_AB) ▸ hG_BG)
  obtain ⟨AH, hA_AH, hAH_BG⟩ := Prop31.line hA_BG
  have hFG_BG : FG ≠ BG := fun e => hAB_FG.not_onLine hB_AB (e ▸ hB_BG)
  obtain ⟨H, hH_FG, hH_AH⟩ := Prop30.meet hAH_BG hG_BG hG_FG hFG_BG
  have hHGF : Between H G F := between_symm (produced_between hEF_BG hAH_BG
    hE_EF hB_BG hA_AH (between_symm hABE) hF_EF hG_BG hH_AH hG_FG hH_FG hH₁_FG hFGH₁)
  have hAE : A ≠ E := ne_of_between_ends hABE
  have hAH_EF_ne : AH ≠ EF := fun e =>
    hAB_FG.not_onLine ((line_unique hAE hA_AB hE_AB (e ▸ hA_AH) hE_EF) ▸ hF_EF) hF_FG
  have hAH_EF : Parallel AH EF := Prop30.parallel hAH_BG hEF_BG hAH_EF_ne
  have hAH : A ≠ H := fun e => hAB_FG.not_onLine hA_AB (e ▸ hH_FG)
  have hHF : H ≠ F := fun e => hAH_EF.not_onLine hH_AH (e ▸ hF_EF)
  -- Let HB be joined.
  have hHB : H ≠ B := fun e => hAB_FG.not_onLine hB_AB (e ▸ hH_FG)
  obtain ⟨HB, hH_HB, hB_HB⟩ := Postulate1 H B hHB
  -- Then, since the straight line HF falls upon the parallels AH, EF, the angles AHF, HFE are
  -- equal to two right angles. [I. 29]
  have hAE_FG : SameSide A E FG := hAB_FG.sameSide hA_AB hE_AB
  have hAHFE : AreParallel H A F E :=
    AreParallel.of_parallel hAH.symm hBEFG.2.1.symm hH_AH hA_AH hF_EF hE_EF hAH_EF
  have h29 : ∠ A H F + ∠ H F E = ∟ + ∟ :=
    Prop29.interior hAHFE (SameSideOf.of_line hHF hH_FG hF_FG hAE_FG)
  -- Therefore the angles BHG, GFE are less than two right angles;
  have hHAEF : Parallelogram H A E F :=
    Parallelogram.of_lines hAH_EF hAB_FG hH_AH hA_AH hE_EF hF_EF hA_AB hE_AB hF_FG hH_FG
  have hlt : ∠ B H F + ∠ H F E < ∟ + ∟ :=
    h29 ▸ add_lt_add_right (∠ H F E) (hHAEF.angle_lt_of_between hABE)
  have hBHG : ∠ B H G = ∠ B H F := angle_onRay_right (OnRay.of_between hHGF) hHB.symm
  have hGFE : ∠ G F E = ∠ H F E := angle_onRay_left (OnRay.of_between (between_symm hHGF)) hBEFG.2.1
  have hlt' : ∠ B H G + ∠ G F E < ∟ + ∟ := by rw [hBHG, hGFE]; exact hlt
  -- and straight lines produced indefinitely from angles less than two right angles meet;
  -- [Post. 5] therefore HB, FE, when produced, will meet.
  have hmeet : ∃ K : Point, OnLine K HB ∧ OnLine K EF ∧ SameSide K B FG :=
    Postulate5 hB_HB hH_HB hH_FG hF_FG hF_EF hE_EF hHF
      (hAB_FG.sameSide hB_AB hE_AB) (by rw [← hBHG, ← hGFE]; exact hlt')
  -- Let them be produced and meet at K;
  /- Postulate 2 produces HB beyond B and FE beyond E; K is the point Postulate 5
     gives, and the produced points name the rays on which K lies. -/
  obtain ⟨K₁, hK₁_HB, hHBK₁, -⟩ := Postulate2 hH_HB hB_HB hHB []
  obtain ⟨K₂, hK₂_EF, hFEK₂, -⟩ := Postulate2 hF_EF hE_EF hBEFG.2.1.symm []
  obtain ⟨K, hK_HB, hK_EF, hKB⟩ := hmeet
  have hH_AB : ¬ OnLine H AB := hAB_FG.symm.not_onLine hH_FG
  have hK_BG : ¬ OnLine K BG := hEF_BG.not_onLine hK_EF
  have hK_FG : ¬ OnLine K FG := not_on_line_of_same_side hKB
  have hK_AB : ¬ OnLine K AB := fun hK =>
    hH_AB ((line_unique (fun e : B = K => hK_BG (e ▸ hB_BG)) hB_HB hK_HB hB_AB hK) ▸ hH_HB)
  -- through the point K let KL be drawn parallel to either EA or FH, [I. 31]
  obtain ⟨KL, hK_KL, hKL_FG⟩ := Prop31.line hK_FG
  have hKL_AB : Parallel KL AB :=
    Prop30.parallel hKL_FG hAB_FG (fun e => hK_AB (e ▸ hK_KL))
  -- and let HA, GB be produced to the points L, M.
  /- Postulate 2 produces HA beyond A and GB beyond B; L and M are taken where they
     meet KL (`Prop30.meet`), on the rays named by the produced points. -/
  obtain ⟨L₁, hL₁_AH, hHAL₁, -⟩ := Postulate2 hH_AH hA_AH hAH.symm []
  obtain ⟨M₁, hM₁_BG, hGBM₁, -⟩ := Postulate2 hG_BG hB_BG hBG.symm []
  have hAH_FG : AH ≠ FG := fun e => hAH_BG.not_onLine (e ▸ hG_FG) hG_BG
  obtain ⟨L, hL_AH, hL_KL⟩ := Prop30.meet hKL_FG hH_FG hH_AH hAH_FG
  obtain ⟨M, hM_BG, hM_KL⟩ := Prop30.meet hKL_FG hG_FG hG_BG hFG_BG.symm
  have hHBK : Between H B K := produced_between hAH_BG hEF_BG hA_AH hB_BG hE_EF hABE
    hH_AH hB_BG hK_EF hB_HB hK_HB hK₁_HB hHBK₁
  have hFEK : Between F E K := produced_between hAB_FG.symm hKL_AB hH_FG hB_AB hK_KL hHBK
    hF_FG hE_AB hK_KL hE_EF hK_EF hK₂_EF hFEK₂
  have hKML : Between K M L := Parallel.between hEF_BG hAH_BG hE_EF hB_BG hA_AH
    (between_symm hABE) hK_EF hM_BG hL_AH ⟨KL, hK_KL, hM_KL, hL_KL⟩
  have hLAH : Between L A H := between_symm (produced_between hAB_FG.symm hKL_AB
    hH_FG hB_AB hK_KL hHBK hH_FG hA_AB hL_KL hA_AH hL_AH hL₁_AH hHAL₁)
  have hGBM : Between G B M := produced_between hAB_FG.symm hKL_AB hH_FG hB_AB hK_KL hHBK
    hG_FG hB_AB hM_KL hB_BG hM_BG hM₁_BG hGBM₁
  -- Then HLKF is a parallelogram, HK is its diameter, and AG, ME are parallelograms, and LB,
  -- BF the so-called complements, about HK;
  have hHLKF : Parallelogram H L K F :=
    Parallelogram.of_lines hAH_EF hKL_FG hH_AH hL_AH hK_EF hF_EF hL_KL hK_KL hF_FG hH_FG
  have hHABG : Parallelogram H A B G :=
    Parallelogram.of_lines hAH_BG hAB_FG hH_AH hA_AH hB_BG hG_BG hA_AB hB_AB hG_FG hH_FG
  have hBMKE : Parallelogram B M K E :=
    Parallelogram.of_lines hEF_BG.symm hKL_AB hB_BG hM_BG hK_EF hE_EF hM_KL hK_KL hE_AB hB_AB
  have hABML : Parallelogram A B M L :=
    Parallelogram.of_lines hKL_AB.symm hAH_BG.symm hA_AB hB_AB hM_KL hL_KL hB_BG hM_BG hL_AH hA_AH
  -- therefore LB is equal to BF. [I. 43]
  have h43 : quadArea A L M B = quadArea G B E F :=
    Prop43.special hHLKF hHBK (between_symm hLAH) (between_symm hKML) (between_symm hFEK)
      (between_symm hHGF) hHABG hBMKE
  have hLB_BF : quadArea A B M L = quadArea G B E F := (quadArea_reverse A B M L).symm.trans h43
  -- But BF is equal to the triangle C;
  have hBF_C : quadArea G B E F = △ C₁ C₂ C₃ := harea.trans harea42
  -- therefore LB is also equal to C. [C. N. 1]
  have hLB_C : quadArea A B M L = △ C₁ C₂ C₃ := CommonNotion1 hLB_BF hBF_C.symm
  -- And, since the angle GBE is equal to the angle ABM, [I. 15]
  have hGBE_ABM : ∠ G B E = ∠ A B M :=
    (Prop15 hABE hGBM ((hAB_FG.triangle hA_AB hB_AB hAB hG_FG).of_between_extend hABE)).2
  -- while the angle GBE is equal to D,
  have hGBE_D : ∠ G B E = ∠ D₁ D D₂ := by
    rw [angle_symm hBG.symm hBE.symm, hEBG, hang42]
  -- the angle ABM is also equal to the angle D.
  have hABM_D : ∠ A B M = ∠ D₁ D D₂ := CommonNotion1 hGBE_ABM.symm hGBE_D.symm
  -- Therefore the parallelogram LB equal to the given triangle C has been applied to the given
  -- straight line AB, in the angle ABM which is equal to D.
  have hGP : OppositeSidesOf G P A B := hGX.trans_opposite hXP
  have hGM : OppositeSidesOf G M A B :=
    OppositeSidesOf.of_between (hAB_FG.triangle hA_AB hB_AB hAB hG_FG) hGBM
  exact ⟨L, M, OppositeSidesOf.sameSideOf hGM hGP, hABML, hABM_D, hLB_C⟩
  -- Q. E. F.

end Elements.BookI
