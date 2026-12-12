import Elements.Figure.Basics
import Elements.BookI.Prop08
import Elements.BookI.Prop11
import Elements.BookI.Prop46
import Elements.BookI.Prop47
import Elements.BookI.Squares

/-!
# Book I, Proposition 48

Euclid's text, in Heath's translation: [`heath/I/48.md`](../../heath/I/48.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Each square is described on its side: its two far corners lie on one side of the
side it stands on. Definition I.22 includes these figure clauses (`Square.iff_figure`),
so the statement asks nothing more of a square, and either side will do.
-/

namespace Elements.BookI

open Tacit

/-- If in a triangle the square on one of the sides be equal to the squares on the remaining two
sides of the triangle, the angle contained by the remaining two sides of the triangle is right. -/
theorem Prop48 {A B C P Q R S T U : Point} (hABC : Triangle A B C)
    (hBC : Square B P Q C) (hBA : Square A B R S) (hAC : Square A C T U)
    (h : quadArea B P Q C = quadArea A B R S + quadArea A C T U) :
    ∠ B A C = ∟ := by
  -- For in the triangle ABC let the square on one side BC be equal to the squares on the sides
  -- BA, AC;
  obtain ⟨AC, hA_AC, hC_AC⟩ := Postulate1 A C hABC.ne₁₃
  -- I say that the angle BAC is right.
  -- For let AD be drawn from the point A at right angles to the straight line AC,
  /- On the other side of AC from B, as in Euclid's figure. I.11 gives a point
     D₀ on the perpendicular; D is then taken on the ray from A through D₀. -/
  obtain ⟨X, hXB, -⟩ := exists_oppositeSidesOf hABC.acb []
  obtain ⟨D₀, hD₀X, hright⟩ :=
    Prop11.construction hABC.ne₁₃ ⟨AC, hA_AC, hC_AC, hA_AC⟩ hXB.triangle
  -- let AD be made equal to BA,
  obtain ⟨D, hD, hAD⟩ := OnRay.exists_len_eq hABC.ne₁₂ hD₀X.triangle.ne₁₃
  -- and let DC be joined.
  have hDB : OppositeSidesOf D B A C := (SameSideOf.of_onRay hD hD₀X).trans_opposite hXB
  have hD_AC : ¬ OnLine D AC := (hDB.oppositeSides hA_AC hC_AC).1
  have hDCne : D ≠ C := fun e => hD_AC (e ▸ hC_AC)
  obtain ⟨DC, hD_DC, hC_DC⟩ := Postulate1 D C hDCne
  have hA_DC : ¬ OnLine A DC := fun hA =>
    hD_AC (line_unique hABC.ne₁₃ hA hC_DC hA_AC hC_AC ▸ hD_DC)
  have hADC : Triangle A D C := (Triangle.of_line hD_DC hC_DC hDCne hA_DC).cab
  have hDAC : ∠ D A C = ∟ := by
    rw [angle_symm hADC.ne₁₂.symm hADC.ne₁₃.symm, angle_onRay_right hD hABC.ne₁₃.symm]
    exact hright C ⟨AC, hA_AC, hC_AC, hC_AC⟩ hABC.ne₁₃.symm
  -- Since DA is equal to AB, the square on DA is also equal to the square on AB.
  /- Euclid speaks of the square on DA without describing it. I.46 describes a square on DA
     (C lies off DA, and either side serves); `Prop46.square_eq` (Proclus' lemma under I.46)
     equates it to the given square on AB, whichever side the given square stands on. -/
  obtain ⟨K, L, hDA0, -, -⟩ := Prop46 hADC.ne₁₂.symm hADC.bac
  have hDA : Square A D K L := hDA0.rotate.rotate.rotate
  have hDA_AB : quadArea A D K L = quadArea A B R S := Prop46.square_eq hDA hBA hAD
  -- Let the square on AC be added to each; therefore the squares on DA, AC are equal to the
  -- squares on BA, AC.
  have hsum : quadArea A D K L + quadArea A C T U = quadArea A B R S + quadArea A C T U :=
    CommonNotion2 hDA_AB rfl
  -- But the square on DC is equal to the squares on DA, AC, for the angle DAC is
  -- right; [I. 47] and the square on BC is equal to the squares on BA, AC, for this is the
  -- hypothesis; therefore the square on DC is equal to the square on BC, so that the side DC
  -- is also equal to BC.
  /- I.46 describes a square on DC (A lies off DC, and either side serves). I.47 accepts the
     described squares on DC and DA together with the given square on AC whichever sides they
     stand on. After the hypothesis equates the squares on DC and BC, `Prop46.side_eq` (the
     converse under I.46) gives equal sides, and `Square.len_eq` reads DC and BC from each. -/
  obtain ⟨V, W, hDC_sq, -, -⟩ := Prop46 hADC.ne₂₃ hADC.bca
  have h47 : quadArea D V W C = quadArea A D K L + quadArea A C T U :=
    Prop47 hADC hDAC hDC_sq hDA hAC
  have hDC_BC : quadArea D V W C = quadArea B P Q C := CommonNotion1 (h47.trans hsum) h
  have hDC : ‖D C‖ = ‖B C‖ :=
    hDC_sq.len_eq.trans ((Prop46.side_eq hDC_sq hBC hDC_BC).trans hBC.len_eq.symm)
  -- And, since DA is equal to AB, and AC is common, the two sides DA, AC are equal to the two
  -- sides BA, AC; and the base DC is equal to the base BC; therefore the angle DAC is equal to
  -- the angle BAC. [I. 8]
  have h8 : ∠ D A C = ∠ B A C := Prop8 hADC hABC hAD rfl hDC
  -- But the angle DAC is right; therefore the angle BAC is also right.
  have hBAC : ∠ B A C = ∟ := h8.symm.trans hDAC
  -- Therefore etc.
  exact hBAC
  -- Q. E. D.

/-- **I.48 for the squares on straight lines** (companion of I.48). If the square on
BC equals the squares on BA and AC, the angle BAC is right. As in Euclid's argument,
draw AD perpendicular to AC and equal to BA. I.47 and the hypothesis give equal squares on DC and BC;
`Prop46.sq` gives equal sides, and I.8 compares the angles DAC and BAC. -/
theorem Prop48.sq {A B C : Point} (hABC : Triangle A B C)
    (h : sq B C = sq B A + sq A C) : ∠ B A C = ∟ := by
  have hyp : Elements.sq B C = Elements.sq A B + Elements.sq A C := by
    rw [sq_symm A B]
    exact h
  obtain ⟨AC, hA_AC, hC_AC⟩ := Postulate1 A C hABC.ne₁₃
  /- Draw the perpendicular on the other side of AC from B, and take AD equal to BA
     on its ray, as in the main proof. -/
  obtain ⟨X, hXB, -⟩ := exists_oppositeSidesOf hABC.acb []
  obtain ⟨D₀, hD₀X, hright⟩ :=
    Prop11.construction hABC.ne₁₃ ⟨AC, hA_AC, hC_AC, hA_AC⟩ hXB.triangle
  obtain ⟨D, hD, hAD⟩ := OnRay.exists_len_eq hABC.ne₁₂ hD₀X.triangle.ne₁₃
  have hDB : OppositeSidesOf D B A C := (SameSideOf.of_onRay hD hD₀X).trans_opposite hXB
  have hADC : Triangle A D C := hDB.triangle.acb
  /- ADC by its corners; DC is joined by Postulate 1 below, in `Prop47.sq` and `Prop46.sq`. -/
  have hDAC : ∠ D A C = ∟ := by
    rw [angle_symm hADC.ne₁₂.symm hADC.ne₁₃.symm, angle_onRay_right hD hABC.ne₁₃.symm]
    exact hright C ⟨AC, hA_AC, hC_AC, hC_AC⟩ hABC.ne₁₃.symm
  /- Equal straight lines have equal squares. Add the square on AC to both. -/
  have hDA_AB : Elements.sq D A = Elements.sq A B := sq_congr ((len_symm D A).trans hAD)
  have hsum : Elements.sq D A + Elements.sq A C = Elements.sq A B + Elements.sq A C :=
    CommonNotion2 hDA_AB rfl
  /- I.47 and the hypothesis give equal squares on DC and BC, hence equal sides. -/
  have h47 : Elements.sq D C = Elements.sq D A + Elements.sq A C := Prop47.sq hADC hDAC
  have hDC_BC : Elements.sq D C = Elements.sq B C := CommonNotion1 (h47.trans hsum) hyp
  have hDC : ‖D C‖ = ‖B C‖ := Prop46.sq hDC_BC
  /- I.8 makes BAC equal to the right angle DAC. -/
  have h8 : ∠ D A C = ∠ B A C := Prop8 hADC hABC hAD rfl hDC
  exact h8.symm.trans hDAC

end Elements.BookI
