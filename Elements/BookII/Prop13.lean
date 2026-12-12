import Elements.Figure.Basics
import Elements.BookII.Rectangles
import Elements.BookI.Prop16
import Elements.BookI.Prop47
import Elements.BookII.Prop07

/-!
# Book II, Proposition 13

Euclid's text, in Heath's translation: [`heath/II/13.md`](../../heath/II/13.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.
-/

namespace Elements.BookII

open Tacit

/-- The foot does not fall beyond X when the angle AXY is acute: the angle AXY would be
an exterior angle of the triangle ADX, and so greater than the right angle at D [I. 16].
Euclid reads this off his figure when he takes the straight line CB to be "cut at random
at D". -/
theorem Prop13.not_beyond {A D X Y : Point} {L : Line} (hX : OnLine X L) (_hY : OnLine Y L)
    (hD_L : OnLine D L) (hA_L : ¬ OnLine A L) (hacute : IsAcute A X Y)
    (hright : ∠ A D X = ∟) : ¬ Between D X Y := by
  intro h
  have hDX : D ≠ X := ne_of_between h
  have hDXA : Triangle D X A := Triangle.of_line hD_L hX hDX hA_L
  have hlt := (BookI.Prop16 hDXA.cab h).1
  rw [angle_symm hDX.symm hDXA.ne₁₃.symm, hright] at hlt
  exact lt_irrefl _ (lt_trans hlt hacute)

/-- In acute-angled triangles the square on the side subtending the acute angle is less than the
squares on the sides containing the acute angle by twice the rectangle contained by one of the
sides about the acute angle, namely that on which the perpendicular falls, and the straight line
cut off within by the perpendicular towards the acute angle. -/
theorem Prop13 {A B C D : Point} (hABC : Triangle A B C) (hB : IsAcute A B C) (hC : IsAcute A C B)
    (hD : Collinear B C D) (hAD : ∀ P : Point, Collinear B C P → P ≠ D → ∠ A D P = ∟) :
    sq A C + (rect C B B D + rect C B B D) = sq C B + sq B A := by
  -- Let ABC be an acute-angled triangle having the angle at B acute, and let AD be drawn from
  -- the point A perpendicular to BC;
  obtain ⟨BC, hB_BC, hC_BC, hD_BC⟩ := hD
  have hA_BC : ¬ OnLine A BC := hABC.bca.off_line hB_BC hC_BC
  /- The foot is neither endpoint, since both base angles are acute. -/
  have hBD : B ≠ D := by
    rintro rfl
    exact Magnitude.ne_of_lt hB (hAD C ⟨BC, hB_BC, hC_BC, hC_BC⟩ hABC.ne₂₃.symm)
  have hCD : C ≠ D := by
    rintro rfl
    exact Magnitude.ne_of_lt hC (hAD B ⟨BC, hB_BC, hC_BC, hB_BC⟩ hABC.ne₂₃)
  have hDBA : Triangle D B A := Triangle.of_line hD_BC hB_BC hBD.symm hA_BC
  have hDCA : Triangle D C A := Triangle.of_line hD_BC hC_BC hCD.symm hA_BC
  have hADB : ∠ A D B = ∟ := hAD B ⟨BC, hB_BC, hC_BC, hB_BC⟩ hBD
  have hADC : ∠ A D C = ∟ := hAD C ⟨BC, hB_BC, hC_BC, hC_BC⟩ hCD
  -- I say that the square on AC is less than the squares on CB, BA by twice the rectangle
  -- contained by CB, BD.
  -- For, since the straight line CB has been cut at random at D,
  /- "Cut off within": the acute angles at B and C exclude a foot beyond either
     end (`Prop13.not_beyond`). -/
  have hCDB : Between C D B := by
    rcases between_cases hCD hBD.symm hABC.ne₂₃.symm hC_BC hD_BC hB_BC with h | h | h
    · exact h
    · exact absurd h (Prop13.not_beyond hC_BC hB_BC hD_BC hA_BC hC hADC)
    · exact absurd (between_symm h) (Prop13.not_beyond hB_BC hC_BC hD_BC hA_BC hB hADB)
  -- the squares on CB, BD are equal to twice the rectangle contained by CB, BD and the square
  -- on DC. [II. 7]
  have h7 : sq C B + sq B D = rect C B B D + rect C B B D + sq D C :=
    Prop7 hCDB
  -- Let the square on DA be added to each;
  have haddDA := CommonNotion2 h7 (rfl : sq D A = sq D A)
  -- therefore the squares on CB, BD, DA are equal to twice the rectangle contained by CB, BD
  -- and the squares on AD, DC.
  have hadd : sq C B + sq B D + sq D A =
      rect C B B D + rect C B B D + (sq A D + sq D C) := by
    rw [haddDA, sq_symm D A]
    ac_rfl
  -- But the square on AB is equal to the squares on BD, DA, for the angle at D is
  -- right; [I. 47]
  have hBDA : ∠ B D A = ∟ := (angle_symm hBD hDBA.ne₁₃.symm).trans hADB
  have h47a : sq A B = sq B D + sq D A := by
    rw [sq_symm A B]
    exact BookI.Prop47.sq hDBA hBDA
  -- and the square on AC is equal to the squares on AD, DC;
  have h47b : sq A C = sq A D + sq D C :=
    BookI.Prop47.sq hDCA.acb hADC
  -- therefore the squares on CB, BA are equal to the square on AC and twice the rectangle CB,
  -- BD,
  have h : sq C B + sq B A = sq A C + (rect C B B D + rect C B B D) := by
    rw [sq_symm B A, h47a, h47b, ← add_assoc, hadd]
    ac_rfl
  -- so that the square on AC alone is less than the squares on CB, BA by twice the rectangle
  -- contained by CB, BD.
  exact h.symm
  -- Therefore etc.
  -- Q. E. D.

end Elements.BookII
