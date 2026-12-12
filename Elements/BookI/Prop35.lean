import Elements.Figure.Basics
import Elements.BookI.Prop04
import Elements.BookI.Prop29
import Elements.BookI.Prop34

/-!
# Book I, Proposition 35

Euclid's text, in Heath's translation: [`heath/I/35.md`](../../heath/I/35.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.
-/

namespace Elements.BookI

open Tacit

/-- The arrangements Euclid leaves out (E between A and D, which Heath reports Proclus
supplying under I.35, or E at D), by the one argument Simson gave for every
arrangement: D too lies between A and F, the triangles EAB, FDC are equal by I.34,
I.29 and I.4, and each
parallelogram is what is left of the trapezium ABCF when one of them is taken away.
There is no point G here, and no case: all that is used is that E is on C's side of AB. -/
theorem Prop35.trapezium {A B C D E F : Point} (h₁ : Parallelogram A B C D)
    (h₂ : Parallelogram E B C F) {AF : Line} (hA : OnLine A AF) (hD : OnLine D AF)
    (hE : OnLine E AF) (hF : OnLine F AF) (hCE : SameSideOf C E A B) :
    quadArea A B C D = quadArea E B C F := by
  obtain ⟨hAEF, Y, hAYC, hBYE⟩ := h₂.between_of_sameSideOf hA hE hF hCE
  obtain ⟨BC, hB, hC⟩ := Postulate1 B C h₁.2.1
  have hAF_BC : Parallel AF BC := (h₁.2.parallel hB hC hD hA).symm
  obtain ⟨hAD, hAB, -, -, -⟩ := Prop34 (A := A) (B := D) (C := B) (D := C) h₁
  obtain ⟨hEF, -, -, -, -⟩ := Prop34 (A := E) (B := F) (C := B) (D := C) h₂
  /- D is on the same ray from A as E, and AD, equal to EF, is less than AF: so D too
     lies between A and F. -/
  have hEray : OnRay E A D := OnRay.of_sameSideOf (hCE.symm.trans h₁.sameSideOf)
    ⟨AF, hA, hD, hE⟩ (ne_of_between hAEF).symm
  have hADF : Between A D F := hEray.symm.between_of_len_lt (OnRay.of_beyond hAEF) (by
    rw [hAD, ← hEF, len_symm E F, len_symm A F]; exact len_lt_of_between (between_symm hAEF))
  /- AE is equal to DF: each, with EF or its equal AD, makes up AF. [C.N. 3] -/
  have hAE_DF : ‖A E‖ = ‖D F‖ := by
    refine CommonNotion3 (c := ‖E F‖) (d := ‖A D‖) ?_ (hEF.trans hAD.symm)
    rw [len_add_of_between hAEF, add_comm, len_add_of_between hADF]
  /- The triangles EAB, FDC are equal. [I. 29, I. 4] -/
  have hFDC : ∠ F D C = ∠ E A B := by
    rw [Prop29.exterior h₁.1.symm.swap_left h₁.2.sameSideOf.symm (between_symm hADF),
      angle_onRay_left hEray h₁.triangle.ne₁₂.symm]
  have h4 : △ A E B = △ D F C :=
    (Prop4 (hAF_BC.triangle hA hE (ne_of_between hAEF) hB)
      (hAF_BC.triangle hD hF (ne_of_between (between_symm hADF)).symm hC)
      hAE_DF hAB hFDC.symm).2.1
  /- Each parallelogram, with its triangle, is the trapezium ABCF. -/
  have hL : quadArea A B C D + △ D F C = △ A B C + △ A C F := by
    rw [← quadArea_reverse A B C D, ← quadArea_eq_add_of_between hADF, quadArea_reverse]
    rfl
  have hR : quadArea E B C F + △ A E B = △ A B C + △ A C F := by
    have hq : quadArea B C E A = quadArea A B C E := quadArea_rotate_of_cross hAYC hBYE
    unfold quadArea at hq ⊢
    rw [area_bac A C F, ← area_cut (A := C) hAEF, area_bac C A E, ← add_assoc, ← hq,
      area_bca E B C, area_cba A E B, area_bac E C F]
    ac_rfl
  exact CommonNotion3 (hL.trans hR.symm) h4.symm

/-- Parallelograms which are on the same base and in the same parallels are equal to one another. -/
theorem Prop35 {A B C D E F : Point} (h₁ : Parallelogram A B C D) (h₂ : Parallelogram E B C F)
    (hAF : ∃ L : Line, OnLine A L ∧ OnLine D L ∧ OnLine E L ∧ OnLine F L) :
    quadArea A B C D = quadArea E B C F := by
  -- Let ABCD, EBCF be parallelograms on the same base BC and in the same parallels AF, BC;
  obtain ⟨AF, hA, hD, hE, hF⟩ := hAF
  obtain ⟨BC, hB, hC⟩ := Postulate1 B C h₁.2.1
  -- I say that ABCD is equal to the parallelogram EBCF.
  /- Euclid's figure: AD and EF have no point in common, and D lies between A and E.
     The shared opposite-side equalities AD = BC, EF = BC, AD = EF hold for every
     arrangement; the arrangement-specific remainder is given once in `key` and applied
     either way round. Of the remaining cases, E at A reuses AD = EF directly, and the
     others go to `Prop35.trapezium`, which takes AD = BC and EF = BC from I.34 again. -/
    -- For, since ABCD is a parallelogram,
  have hAF_BC : Parallel AF BC := (h₁.2.parallel hB hC hD hA).symm
    -- AD is equal to BC. [I. 34]
  have hAD : ‖A D‖ = ‖B C‖ := (Prop34 (A := A) (B := D) (C := B) (D := C) h₁).1
    -- For the same reason also
    -- EF is equal to BC,
  have hEF : ‖E F‖ = ‖B C‖ := (Prop34 (A := E) (B := F) (C := B) (D := C) h₂).1
    -- so that AD is also equal to EF; [C. N. 1]
  have hAD_EF : ‖A D‖ = ‖E F‖ := CommonNotion1 hAD hEF
  have key : ∀ {A D E F : Point}, Parallelogram A B C D → Parallelogram E B C F →
      OnLine A AF → OnLine D AF → OnLine E AF → OnLine F AF →
      ‖A D‖ = ‖E F‖ → Between A D E →
      quadArea A B C D = quadArea E B C F := by
    intro A D E F h₁ h₂ hA hD hE hF hAD_EF hADE
    -- and DE is common;
    /- G lies between E and B and between D and C; E lies between D and F.
       These are the orders Euclid reads from his figure. -/
    obtain ⟨G, hEGB, hDGC, hDEF⟩ := h₁.sameBase_cross h₂ hA hD hF hADE
    -- therefore the whole AE is equal to the whole DF. [C. N. 2]
    have hAE_DF : ‖A E‖ = ‖D F‖ := by
      have := CommonNotion2 hAD_EF (rfl : ‖D E‖ = ‖D E‖)
      rw [len_add_of_between hADE, add_comm, len_add_of_between hDEF] at this
      exact this
    -- But AB is also equal to DC; [I. 34]
    have hAB : ‖A B‖ = ‖D C‖ := (Prop34 (A := A) (B := D) (C := B) (D := C) h₁).2.1
    -- therefore the two sides EA, AB are equal to the two sides FD, DC respectively,
    have hAEB : Triangle A E B := hAF_BC.triangle hA hE (ne_of_between_ends hADE) hB
    have hDFC : Triangle D F C := hAF_BC.triangle hD hF (ne_of_between_ends hDEF) hC
    -- and the angle FDC is equal to the angle EAB, the exterior to the interior; [I. 29]
    have hADF : Between A D F := between_of_between_right hADE hDEF
    have hFDC : ∠ F D C = ∠ E A B := by
      rw [Prop29.exterior h₁.1.symm.swap_left h₁.2.sameSideOf.symm (between_symm hADF),
        angle_onRay_left (OnRay.of_beyond hADE) h₁.triangle.ne₁₂.symm]
    -- therefore the base EB is equal to the base FC,
    -- and the triangle EAB will be equal to the triangle FDC. [I. 4]
    have h4 := Prop4 hAEB hDFC hAE_DF hAB hFDC.symm
    have hEB_FC : ‖E B‖ = ‖F C‖ := h4.1
    have htri : △ A E B = △ D F C := h4.2.1
    -- Let DGE be subtracted from each;
    /- ABGD is named from B, so that its diameter is BD. Each taking away is
       written as a cutting (`area_cut_quad`). -/
    have e₁ : △ A E B = quadArea B G D A + △ D G E := by
      rw [area_bac A E B, area_cut_quad (between_symm hADE) hEGB, quadArea_cbad, area_cba E G D]
    have e₂ : △ D F C = quadArea E G C F + △ D G E := area_cut_quad hDEF hDGC
    -- therefore the trapezium ABGD which remains is equal to the trapezium EGCF which
    -- remains. [C. N. 3]
    have trap : quadArea B G D A = quadArea E G C F :=
      CommonNotion3 (e₁.symm.trans (htri.trans e₂)) rfl
    -- Let the triangle GBC be added to each;
    -- therefore the whole parallelogram ABCD is equal to the whole parallelogram EBCF. [C. N. 2]
    have hsum := CommonNotion2 trap (rfl : △ G B C = △ G B C)
    have hL : quadArea A B C D = quadArea B G D A + △ G B C := by
      rw [← h₁.quadArea_dcba, quadArea_eq_add_of_between hDGC, quadArea_cbad, area_acb G C B]
    have hR : quadArea E B C F = quadArea E G C F + △ G B C := quadArea_eq_add_of_between hEGB
    have harea : quadArea A B C D = quadArea E B C F := by rw [hL, hR, hsum]
    exact harea
  -- Therefore etc.
  /- Proclus adds the other two cases; Heath describes the one with E between A and D (vol. 1,
     p. 328). When E is A, equal lengths on the same ray make F equal to D. Otherwise E is on
     C's side of AB, or A on C's side of EB, and `Prop35.trapezium` takes the equal triangles
     from one trapezium, as Simson does, with the parallelograms exchanged in the second case. -/
  have hequal : quadArea A B C D = quadArea E B C F := by
    by_cases hADE : Between A D E
    · exact key h₁ h₂ hA hD hE hF hAD_EF hADE
    by_cases hEFA : Between E F A
    · exact (key h₂ h₁ hE hF hA hD hAD_EF.symm hEFA).symm
    by_cases hEA : E = A
    · subst hEA
      have hFray : OnRay F E D :=
        OnRay.of_sameSideOf (h₂.sameSideOf.symm.trans h₁.sameSideOf) ⟨AF, hE, hD, hF⟩
          (h₂.sameSideOf.symm.triangle.ne₁₃.symm)
      rw [hFray.eq_of_len_eq hAD_EF.symm]
    · rcases (AreParallel.of_parallel (Ne.symm hEA) h₁.2.1 hA hE hB hC hAF_BC).sameSideOf_or
        with h | h
      · exact Prop35.trapezium h₁ h₂ hA hD hE hF h
      · exact (Prop35.trapezium h₂ h₁ hE hF hA hD h).symm
  exact hequal
  -- Q. E. D.

end Elements.BookI
