import Elements.Figure.Basics
import Elements.BookII.Rectangles
import Elements.BookI.HelpersParallels
import Elements.BookI.Prop13
import Elements.BookI.Prop31
import Elements.BookI.Prop34
import Elements.BookI.Prop36
import Elements.BookI.Prop43
import Elements.BookI.Prop46

/-!
# Book II, Proposition 5

Euclid's text, in Heath's translation: [`heath/II/05.md`](../../heath/II/05.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.
-/

namespace Elements.BookII

open Tacit

/-- If a straight line be cut into equal and unequal segments, the rectangle contained by the
unequal segments of the whole together with the square on the straight line between the points
of section is equal to the square on the half. -/
theorem Prop5 {A B C D : Point} (hACB : Between A C B) (hAC : ‖A C‖ = ‖C B‖) (hADB : Between A D B)
    (hDC : D ≠ C) :
    rect A D D B + sq C D = sq C B := by
  -- For let a straight line AB be cut into equal segments at C and into unequal segments at D;
  -- I say that the rectangle contained by AD, DB together with the square on CD is equal to
  -- the square on CB.
  /- Euclid's figure puts D between C and B; the other side is the same with A
     and B exchanged. -/
  have euclid : ∀ {A B C D : Point}, Between A C B → ‖A C‖ = ‖C B‖ → Between C D B →
      rect A D D B + sq C D = sq C B := by
    intro A B C D hACB hAC hCDB
    have hCB : C ≠ B := ne_of_between_ends hCDB
    -- For let the square CEFB be described on CB, [I. 46]
    obtain ⟨E, F, hsq, hp, hCEFB⟩ := Square.on hCB
    -- and let BE be joined;
    -- through D let DG be drawn parallel to either CE or BF,
    -- through H again let KM be drawn parallel to either AB or EF,
    obtain ⟨G, H, L, M, hBHE, hEGF, hCLE, hFMB, hDHG, hLHM, hBDHM, hHLEG⟩ := hp.figure hCDB
    -- and again through A let AK be drawn parallel to either CL or BM. [I. 31]
    obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B (ne_of_between_ends hACB)
    have hC_AB : OnLine C AB := on_line_of_between_ends hACB hA_AB hB_AB
    have hD_AB : OnLine D AB := on_line_of_between_ends hCDB hC_AB hB_AB
    obtain ⟨KM, hL_KM, hM_KM⟩ := Postulate1 L M (ne_of_between_ends hLHM)
    have hH_KM : OnLine H KM := on_line_of_between_ends hLHM hL_KM hM_KM
    have hKM_AB : Parallel KM AB := (hBDHM.1.parallel hB_AB hD_AB hH_KM hM_KM).symm
    obtain ⟨K, hK_KM, hLCAK⟩ :=
      BookI.Prop31.parallelogram hKM_AB hL_KM hC_AB hA_AB (ne_of_between hACB).symm
    -- Then, since the complement CH is equal to the complement HF, [I. 43]
    have hBCEF : Parallelogram B C E F := hp.rotate.rotate.rotate
    have hBDC : Between B D C := between_symm hCDB
    have h43 : quadArea D C L H = quadArea M H G F :=
      BookI.Prop43.special hBCEF hBHE hBDC hCLE hEGF hFMB hBDHM hHLEG
    obtain ⟨hDCLH, hMHGF⟩ := hBCEF.complements hBHE hBDC hCLE hEGF hFMB hBDHM hHLEG
    rw [← hDCLH.quadArea_rotate, ← hMHGF.quadArea_rotate] at h43
    -- let DM be added to each;
    have hadd := CommonNotion2 h43 (rfl : quadArea D H M B = quadArea D H M B)
    -- therefore the whole CM is equal to the whole DF.
    have hCM := quadArea_add_of_parallelograms hDCLH.rotate hBDHM.rotate hCDB hLHM
    have hDF := quadArea_add_of_parallelograms hBDHM.rotate.reverse hMHGF.rotate.reverse hDHG
      (between_symm hFMB)
    rw [quadArea_reverse D G F B, quadArea_reverse D H M B,
      quadArea_reverse H G F M] at hDF
    have hCM_DF : quadArea C L M B = quadArea D G F B := by
      rw [hCM, hDF]
      exact hadd.trans (add_comm _ _)
    -- But CM is equal to AL,
    -- since AC is also equal to CB; [I. 36]
    obtain ⟨CE, hC_CE, hE_CE⟩ := Postulate1 C E hp.1.1
    obtain ⟨BF, hB_BF, hF_BF⟩ := Postulate1 B F hp.1.2.1.symm
    have hL_CE : OnLine L CE := on_line_of_between_ends hCLE hC_CE hE_CE
    have hM_BF : OnLine M BF := on_line_of_between_ends hFMB hF_BF hB_BF
    have hCE_BF : Parallel CE BF := hp.1.parallel hC_CE hE_CE hF_BF hB_BF
    have hLCBM : Parallelogram L C B M :=
      ⟨AreParallel.of_parallel (ne_of_between hCLE).symm (ne_of_between (between_symm hFMB))
          hL_CE hC_CE hB_BF hM_BF hCE_BF,
        AreParallel.of_parallel hCB (ne_of_between_ends hLHM).symm hC_AB hB_AB hM_KM hL_KM
          hKM_AB.symm⟩
    have h36 : quadArea L C B M = quadArea K A C L :=
      BookI.Prop36 hLCBM hLCAK.rotate.rotate.rotate.reverse hAC.symm
        ⟨KM, hL_KM, hM_KM, hK_KM, hL_KM⟩ ⟨AB, hC_AB, hB_AB, hA_AB, hC_AB⟩
    rw [quadArea_reverse L M B C, hLCBM.reverse.rotate.rotate.rotate.quadArea_rotate,
      quadArea_reverse K L C A, hLCAK.rotate.rotate.quadArea_rotate] at h36
    -- therefore AL is also equal to DF.
    have hAL_DF : quadArea A K L C = quadArea D G F B := CommonNotion1 h36.symm hCM_DF.symm
    -- Let CH be added to each;
    have hadd₂ := CommonNotion2 hAL_DF (rfl : quadArea C L H D = quadArea C L H D)
    -- therefore the whole AH is equal to the gnomon NOP.
    /- AH is AL and CH together: C lies between A and D, and L between K and H,
       the parallels AK, CL, DH keeping order. -/
    have hACD : Between A C D := between_cut hACB hCDB
    have hKLH : Between K L H := hACD.of_sameSide hC_CE
      (same_side_symm (hLCAK.1.symm.sameSideOf.sameSide hL_CE hC_CE))
      (same_side_symm (hDCLH.2.symm.swap_left.sameSideOf.sameSide hC_CE hL_CE))
      hL_CE ⟨KM, hK_KM, hL_KM, hH_KM⟩
    have hgnomon : quadArea A K H D =
        quadArea D H M B + quadArea H G F M + quadArea C L H D := by
      rw [quadArea_add_of_parallelograms hLCAK.rotate.rotate hDCLH.rotate hACD hKLH, hadd₂, hDF]
    -- But AH is the rectangle AD, DB, for DH is equal to DB,
    have hDM : Square B D H M :=
      hsq.rotate.rotate.rotate.about_diameter hBCEF hBHE hBDC (between_symm hFMB) hBDHM
    have hDH_DB : ‖D H‖ = ‖D B‖ := hDM.1.symm.trans (len_symm B D)
    have hAD : A ≠ D := ne_of_between_ends hACD
    have hDAKH : Parallelogram D A K H :=
      ⟨AreParallel.of_parallel hAD.symm (ne_of_between_ends hKLH) hD_AB hA_AB hK_KM hH_KM
          hKM_AB.symm,
        BookI.Prop30 hLCAK.1.symm hDCLH.2.symm.swap_right
          (Triangle.of_line hK_KM hH_KM (ne_of_between_ends hKLH)
            (hKM_AB.symm.not_onLine hA_AB)).cab⟩
    have hH_AB : ¬ OnLine H AB := fun h => hKM_AB.not_onLine hH_KM h
    /- The angle HDA is right. DH stands on the straight line AB, so the angles BDH,
       HDA together are two right angles [I. 13]. BDH is the square's right angle;
       taking it from each leaves HDA a right angle (Common Notion 3). -/
    have hright : ∠ H D A = ∟ := by
      have hBDA : Between B D A := between_of_between_left (between_symm hACB) hBDC
      have h13 : ∠ B D H + ∠ H D A = ∟ + ∟ :=
        BookI.Prop13 hBDA (Triangle.of_line hB_AB hA_AB (ne_of_between_ends hBDA) hH_AB)
      rw [hDM.2.2.2.2.1, add_comm ∟] at h13
      exact CommonNotion3 h13 rfl
    have hAHrect : quadArea D A K H = rect A D D B :=
      (Rectangle.of_right hDAKH hright).eq_rect (len_symm D A) hDH_DB
    -- therefore the gnomon NOP is also equal to the rectangle AD, DB.
    have hNOP : quadArea D H M B + quadArea H G F M + quadArea C L H D = rect A D D B :=
      (hgnomon.symm.trans hDAKH.quadArea_rotate).trans hAHrect
    -- Let LG, which is equal to the square on CD, be added to each;
    have hLG : Square E G H L :=
      hsq.rotate.about_diameter hp.rotate (between_symm hBHE) hEGF (between_symm hCLE)
        hHLEG.rotate.rotate
    obtain ⟨-, hDC_HL, -, -, -⟩ := BookI.Prop34 (A := D) (B := H) (C := C) (D := L) hDCLH
    have hLGsq : quadArea H L E G = sq C D := by
      rw [quadArea_rotate₂ E G H L, hLG.eq_sq hHLEG.rotate.rotate]
      exact sq_congr ((hLG.1.trans hLG.2.1).trans (hDC_HL.symm.trans (len_symm D C)))
    -- therefore the gnomon NOP and LG are equal to the rectangle contained by AD, DB and the
    -- square on CD.
    have hadd₃ := CommonNotion2 hNOP hLGsq
    -- But the gnomon NOP and LG are the whole square CEFB, which is described on CB;
    have hwhole := hBCEF.about_diameter hBHE hBDC hCLE hEGF hFMB hBDHM hHLEG
    rw [← hBDHM.quadArea_rotate, ← hDCLH.quadArea_rotate,
      ← hMHGF.quadArea_rotate] at hwhole
    -- therefore the rectangle contained by AD, DB together with the square on CD is equal to the
    -- square on CB.
    rw [← hadd₃, ← hCEFB, hBCEF.quadArea_rotate, hwhole]
    ac_rfl
  /- D falls between A and C, or between C and B, for it cannot be C itself, the
     segments being unequal. The second is Euclid's case; for the first we exchange
     A and B. -/
  obtain ⟨AB, hA, hC, hB⟩ := collinear_of_between hACB
  have hD : OnLine D AB := on_line_of_between_ends hADB hA hB
  rcases between_cases (ne_of_between hACB) hDC.symm (ne_of_between hADB) hA hC hD with
    hACD | hCAD | hADC
  · exact euclid hACB hAC (between_inner hACD hADB)
  · exact False.elim ((OnRay.of_between hACB).not_between (OnRay.of_between hADB) hCAD)
  · have heq := euclid (between_symm hACB)
      ((len_symm B C).trans (hAC.symm.trans (len_symm A C)))
      (between_symm hADC)
    rw [rect_comm, rect_congr (len_symm D A) (len_symm B D),
      sq_congr ((len_symm C A).trans hAC)] at heq
    exact heq
  -- Therefore etc.
  -- Q. E. D.

end Elements.BookII
