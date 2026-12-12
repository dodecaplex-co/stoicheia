import Elements.Figure.Basics
import Elements.BookI.Prop11
import Elements.BookI.Prop29
import Elements.BookI.Prop31
import Elements.BookI.Prop34
import Elements.BookI.HelpersParallels

/-!
# Book I, Proposition 46

Euclid's text, in Heath's translation: [`heath/I/46.md`](../../heath/I/46.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

The construction is proved once, in `Prop46.construction`, under Euclid's sentences,
and keeps the parallelogram ADEB it draws. `Prop46` states the square alone;
`Square.parallelogram_of_prop46` identifies a given square with the square I.46
describes on the same base and on the same side, so that the given square has the
parallels drawn here, as I.47 needs.

After the proposition, in `HelpersSquares.lean`, come two corollaries that Euclid
assumes in I.48 and that Heath reports Proclus proving here: squares described on
equal straight lines are equal (`Prop46.square_eq`), and equal squares are
described on equal straight lines (`Prop46.side_eq`).
-/

namespace Elements.BookI

open Tacit

/-- On a given straight line to describe a square. -/
theorem Prop46 {A B P : Point} (hAB : A ≠ B) (hP : ¬ Collinear A B P) :
    ∃ D E : Point, Square A D E B ∧ SameSideOf D P A B ∧ SameSideOf E P A B := by
  /- Euclid's construction and proof are below, in `Prop46.construction`, which also keeps
     the parallelogram ADEB it draws: I.47's squares take their parallels from it
     (`Square.parallelogram_of_prop46`). The proposition states the square alone. -/
  obtain ⟨D, E, hsquare, -, hDP, hEP⟩ := construction hAB hP
  exact ⟨D, E, hsquare, hDP, hEP⟩
where
  /-- I.46's construction and proof, keeping the parallelogram ADEB. -/
  construction {A B P : Point} (hAB : A ≠ B) (hP : ¬ Collinear A B P) :
      ∃ D E : Point, Square A D E B ∧ Parallelogram A D E B ∧
        SameSideOf D P A B ∧ SameSideOf E P A B := by
    -- Let AB be the given straight line; thus it is required to describe a square on the
    -- straight line AB.
    obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B hAB
    -- Let AC be drawn at right angles to the straight line AB from the point A on it [I. 11],
    obtain ⟨C, hCP, hAC⟩ := Prop11.construction hAB ⟨AB, hA_AB, hB_AB, hA_AB⟩ hP
    have hBAC : ∠ B A C = ∟ := hAC B ⟨AB, hA_AB, hB_AB, hB_AB⟩ hAB.symm
    -- and let AD be made equal to AB; through the point D let DE be drawn parallel to AB, and
    -- through the point B let BE be drawn parallel to AD. [I. 31]
    /- A circle about A with distance AB gives D on the ray AC (Postulate 3).
       C need not lie beyond D. -/
    obtain ⟨D, hD, hAD⟩ := OnRay.exists_len_eq hAB hCP.triangle.ne₁₃
    have hDP : SameSideOf D P A B := SameSideOf.of_onRay hD hCP
    have hABD : Triangle A B D := hDP.triangle
    obtain ⟨DE, hD_DE, hDE_AB⟩ := Prop31.line (hABD.off_line hA_AB hB_AB)
    /- `Prop31.line` draws BE parallel to AD, and `Prop30.meet` (I.30) finds where DE meets BE at E. -/
    obtain ⟨AD, hA_AD, hD_AD, hB_AD⟩ := hABD.acb.side_line
    obtain ⟨BE, hB_BE, hBE_AD⟩ := Prop31.line hB_AD
    have hDE_AD : DE ≠ AD := fun e => hDE_AB.not_onLine (e ▸ hA_AD) hA_AB
    obtain ⟨E, hE_DE, hE_BE⟩ := Prop30.meet hBE_AD hD_AD hD_DE hDE_AD
    -- Therefore ADEB is a parallelogram; therefore AB is equal to DE, and AD to BE. [I. 34]
    have hADEB : Parallelogram A D E B :=
      Parallelogram.of_lines hBE_AD.symm hDE_AB hA_AD hD_AD hE_BE hB_BE hD_DE hE_DE hB_AB hA_AB
    have hDE : D ≠ E := hADEB.2.1
    have hEB : E ≠ B := hADEB.1.2.1
    obtain ⟨hAB_DE, hAD_BE, -, -, -⟩ := Prop34 hADEB
    -- But AB is equal to AD; therefore the four straight lines BA, AD, DE, EB are equal to one
    -- another; therefore the parallelogram ADEB is equilateral.
    have h₁ : ‖A D‖ = ‖D E‖ := hAD.trans hAB_DE
    have h₂ : ‖D E‖ = ‖E B‖ :=
      hAB_DE.symm.trans (hAD.symm.trans (hAD_BE.trans (len_symm B E)))
    have h₃ : ‖E B‖ = ‖B A‖ :=
      (len_symm E B).trans (hAD_BE.symm.trans (hAD.trans (len_symm A B)))
    -- I say next that it is also right-angled.
    have hright : ∠ B A D = ∟ ∧ ∠ A D E = ∟ ∧ ∠ D E B = ∟ ∧ ∠ E B A = ∟ := by
      -- For, since the straight line AD falls upon the parallels AB, DE, the angles BAD, ADE are
      -- equal to two right angles. [I. 29]
      have h29 : ∠ B A D + ∠ A D E = ∟ + ∟ :=
        Prop29.interior hADEB.2.symm.swap_left hADEB.sameSideOf.symm
      -- But the angle BAD is right; therefore the angle ADE is also right.
      have hBAD : ∠ B A D = ∟ := (angle_onRay_right hD hAB.symm).trans hBAC
      have hADE : ∠ A D E = ∟ := by
        rw [hBAD] at h29
        exact CommonNotion3 (c := ∟) (d := ∟) (by rw [add_comm]; exact h29) rfl
      -- And in parallelogrammic areas the opposite sides and angles are equal to one
      -- another; [I. 34] therefore each of the opposite angles ABE, BED is also right.
      obtain ⟨-, -, hBAD_DEB, hABE_ADE, -⟩ := Prop34 hADEB
      have hABE : ∠ A B E = ∟ := hABE_ADE.trans hADE
      have hBED : ∠ B E D = ∟ :=
        (angle_symm hEB.symm hDE).trans (hBAD_DEB.symm.trans hBAD)
      -- Therefore ADEB is right-angled.
      exact ⟨hBAD, hADE, (angle_symm hDE hEB.symm).trans hBED,
        (angle_symm hEB hAB).trans hABE⟩
    -- And it was also proved equilateral.
    have hequil : ‖A D‖ = ‖D E‖ ∧ ‖D E‖ = ‖E B‖ ∧ ‖E B‖ = ‖B A‖ := ⟨h₁, h₂, h₃⟩
    -- Therefore it is a square; and it is described on the straight line AB.
    have hsquare : Square A D E B := Square.iff_figure.mpr
      ⟨⟨hequil.1, hequil.2.1, hequil.2.2, hright⟩, hADEB.sameSideOf,
        hADEB.rotate.sameSideOf, hADEB.rotate.rotate.sameSideOf,
        hADEB.rotate.rotate.rotate.sameSideOf⟩
    have hEP : SameSideOf E P A B :=
      hADEB.rotate.rotate.rotate.sameSideOf.swap.symm.trans hDP
    exact ⟨D, E, hsquare, hADEB, hDP, hEP⟩
    -- Q. E. F.

end Elements.BookI
