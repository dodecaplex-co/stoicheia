import Elements.Figure.Basics
import Elements.BookI.Prop04
import Elements.BookI.Prop13
import Elements.BookI.Prop14
import Elements.BookI.Prop17
import Elements.BookI.Prop41
import Elements.BookI.Prop46
import Elements.BookI.HelpersParallels
import Elements.BookI.HelpersSquares

/-!
# Book I, Proposition 47

Euclid's text, in Heath's translation: [`heath/I/47.md`](../../heath/I/47.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

`Prop47` takes squares independently on either side of each base, their far corners
together. It describes outward squares by I.46 and carries Euclid's angle additions and
parallelograms BL, CL on them. The given squares take their areas by
`Prop46.square_eq`. The former outward companion Prop47.special is deprecated in
`Elements/Deprecated.lean`: its six side hypotheses were unused by `Prop47`.

Before the proposition, `Prop47.within` says where the squares fall: a fact of
Euclid's figure, used in the angle additions and in dividing the square BDEC.
-/

namespace Elements.BookI

open Tacit

/-- Where the squares fall. If the angle ABC is less than a right angle, and BD
stands at right angles to BC on the other side of it from A, then C lies within
the angle ABD: on A's side of BD, and on D's side of BA. Euclid reads this
off his figure when he adds the angle ABC to the right angles DBC, FBA, and
again when he takes the parallelograms BL, CL to make up the square BDEC.

Produce DB to P. Then P is on A's side of BC, and the angle CBP is right, for
with the right angle DBC it makes two right angles [I. 13]. The angle CBA is less
than a right angle, so BA falls within the right angle CBP (`sameSideOf_of_angle_lt`);
and when BA falls within the angle CBP, BC falls within the angle ABD on the
other side (`SameSideOf.within_adjacent`). [I. 13] -/
theorem Prop47.within {A B C D : Point} (hABC : Triangle A B C) (hD : OppositeSidesOf D A B C)
    (hCBD : ∠ C B D = ∟) (hacute : ∠ A B C < ∟) :
    SameSideOf C A B D ∧ SameSideOf C D B A := by
  have hBCD : Triangle B C D := hD.triangle
  /- DB is produced to P, which falls on A's side of BC. -/
  obtain ⟨P, hDBP⟩ := produce hBCD.ne₁₃.symm
  have hAP : SameSideOf A P B C :=
    ((OppositeSidesOf.of_between hBCD.bac hDBP).swap.sameSideOf hD).symm
  /- The angle CBP is right, for the angle DBC is. [I. 13] -/
  have h13 : ∠ D B C + ∠ C B P = ∟ + ∟ := Prop13 hDBP (hBCD.acb.bac.of_between_extend hDBP)
  have hCBP : ∠ C B P = ∟ := CommonNotion3 ((add_comm _ _).trans h13)
    ((angle_symm hBCD.ne₁₃.symm hBCD.ne₁₂.symm).trans hCBD)
  /- The angle CBA, being less, lies within it; so BC lies within the angle ABD. -/
  have hAC : SameSideOf A C B P := sameSideOf_of_angle_lt hAP (by
    rw [hCBP, angle_symm hBCD.ne₁₂.symm hABC.ne₁₂]; exact hacute)
  exact SameSideOf.within_adjacent (between_symm hDBP) hAC hAP

/-- In right-angled triangles the square on the side subtending the right angle is equal to the
squares on the sides containing the right angle. -/
theorem Prop47 {A B C D E F G H K : Point}
    (hABC : Triangle A B C) (hright : ∠ B A C = ∟)
    (hBDEC : Square B D E C) (hABFG : Square A B F G) (hACKH : Square A C K H) :
    quadArea B D E C = quadArea A B F G + quadArea A C K H := by
  -- Let ABC be a right-angled triangle having the angle BAC right;
  -- I say that the square on BC is equal to the squares on BA, AC.
  /- The given squares may stand on either side. We describe outward squares for
     Euclid's argument, then carry their areas to the given squares. -/
  -- For let there be described on BC the square BDEC, and on BA, AC the squares GB,
  -- HC; [I. 46]
  /- The outward squares keep the parallels drawn by I.46 (`Prop46.outward_square`).
     In the argument below their corners take Euclid's letters. -/
  obtain ⟨D', E', hsBC, hpBC, hD', hE'⟩ := Prop46.outward_square hABC.bca
  obtain ⟨F', G', hsBA, hpBA, hF', hG'⟩ := Prop46.outward_square hABC.bac
  obtain ⟨K', H', hsCA, hpCA, hK', hH'⟩ := Prop46.outward_square hABC.cab
  have outward : quadArea B D' E' C = quadArea A B F' G' + quadArea A C K' H' := by
    let D := D'
    let E := E'
    let F := F'
    let G := G'
    let H := H'
    let K := K'
    have hBDEC : Square B D E C := hsBC
    have hABFG : Square A B F G := hsBA.rotate.rotate.rotate
    have hACKH : Square A C K H := hsCA.rotate.rotate.rotate
    have hD : OppositeSidesOf D A B C := hD'
    have hE : OppositeSidesOf E A B C := hE'
    have hF : OppositeSidesOf F C A B := hF'.swap
    have hG : OppositeSidesOf G C A B := hG'.swap
    have hK : OppositeSidesOf K B A C := hK'.swap
    have hH : OppositeSidesOf H B A C := hH'.swap
    have hpsq : Parallelogram B D E C := hpBC
    have hABFGpar : Parallelogram A B F G := hpBA.rotate.rotate.rotate
    have hACKHpar : Parallelogram A C K H := hpCA.rotate.rotate.rotate
    obtain ⟨⟨-, -, -, hCBD, -, -, hECB⟩, -⟩ := Square.iff_figure.mp hBDEC
    have hBD_BC : ‖B D‖ = ‖B C‖ := hBDEC.len_eq.symm
    have hCE_CB : ‖C E‖ = ‖C B‖ := hBDEC.rotate.rotate.rotate.len_eq
    have hBCE : ∠ B C E = ∟ :=
      (angle_symm hABC.ne₂₃ hE.triangle.ne₂₃.symm).trans hECB
    -- through A let AL be drawn parallel to either BD or CE,
    /- I.17 makes the angles at B and C acute. With the outward squares,
       `Prop47.within` puts A between the straight lines BD and CE. -/
    obtain ⟨hacB, hacC⟩ := Prop17.acute hABC hright
    obtain ⟨hCA_BD, -⟩ := Prop47.within hABC hD hCBD hacB
    obtain ⟨hBA_CE, -⟩ := Prop47.within hABC.acb hE.swap hBCE hacC
    obtain ⟨X, L, hBXC, hDLE, P₁, P₂, hXLA⟩ :=
      Parallelogram.split_through hpsq hCA_BD hBA_CE
    -- and let AD, FC be joined.
    /- Points on opposite sides of a straight line are two points, so D is not A, nor F
       C, and Postulate 1 joins AD and FC. Their incidences put B off AD and FC, giving the
       triangles for I.4 below. The second half uses AE and BK in the same way. -/
    obtain ⟨AD, hA_AD, hD_AD⟩ := Postulate1 A D hD.ne.symm
    obtain ⟨FC, hF_FC, hC_FC⟩ := Postulate1 F C hF.ne
    -- Then, since each of the angles BAC, BAG is right, it follows that with a straight line BA,
    -- and at the point A on it, the two straight lines AC, AG not lying on the same side make
    -- the adjacent angles equal to two right angles; therefore CA is in a straight line with
    -- AG. [I. 14]
    have hCAG : Between C A G := Prop14 hG.symm.swap (by
      rw [hright, angle_symm hABC.ne₁₂.symm hG.triangle.ne₁₃.symm, hABFG.2.2.2.1])
    -- For the same reason BA is also in a straight line with AH.
    have hBAH : Between B A H := Prop14 hH.symm.swap (by
      rw [angle_symm hABC.ne₁₃.symm hABC.ne₁₂.symm, hright,
        angle_symm hABC.ne₁₃.symm hH.triangle.ne₁₃.symm, hACKH.2.2.2.1])
    /- Euclid proves one half and then says "similarly". We give these sentences
       once over any letters, using the straightness and acute angle already
       proved, and apply them at B and at C. -/
    have half : ∀ {A B C D F G X L : Point} {AD FC : Line},
        OnLine A AD → OnLine D AD → OnLine F FC → OnLine C FC → Triangle A B C →
        ‖B D‖ = ‖B C‖ → ∠ C B D = ∟ → OppositeSidesOf D A B C →
        Square A B F G → OppositeSidesOf F C A B → Parallelogram A B F G →
        Between C A G → ∠ A B C < ∟ → Parallelogram X B D L → Collinear X L A →
        quadArea X B D L = quadArea A B F G := by
      intro A B C D F G X L AD FC hA_AD hD_AD hF_FC hC_FC
        hABC hBD hCBD hD hsq hF hpsq hCAG hacute hp hX
      obtain ⟨⟨hAB_BF, -, -, -, hABF, -, -⟩, -⟩ := Square.iff_figure.mp hsq
      -- And, since the angle DBC is equal to the angle FBA: for each is right: let the angle ABC
      -- be added to each; therefore the whole angle DBA is equal to the whole angle FBC. [C. N. 2]
      obtain ⟨hCA_BD, hCD_BA⟩ := Prop47.within hABC hD hCBD hacute
      obtain ⟨hAC_BF, hAF_BC⟩ := Prop47.within hABC.cba hF.swap hABF
        (by rw [angle_symm hABC.ne₂₃.symm hABC.ne₁₂]; exact hacute)
      have hrights : ∠ C B D = ∠ F B A :=
        hCBD.trans ((angle_symm hAC_BF.1.symm hABC.ne₁₂).trans hABF).symm
      have hABD : ∠ A B D = ∠ F B C := by
        rw [angle_add_of_within hCD_BA hCA_BD, angle_add_of_within hAC_BF hAF_BC, add_comm (∠ A B C)]
        exact CommonNotion2 hrights rfl
      -- And, since DB is equal to BC, and FB to BA, the two sides AB, BD are equal to the two
      -- sides FB, BC respectively; and the angle ABD is equal to the angle FBC; therefore the base
      -- AD is equal to the base FC, and the triangle ABD is equal to the triangle FBC. [I. 4]
      obtain ⟨BA, hB_BA, hA_BA⟩ := collinear_of_two B A
      obtain ⟨BF, hB_BF, hF_BF⟩ := collinear_of_two B F
      have hD_BA : ¬ OnLine D BA :=
        not_on_line_of_same_side (hCD_BA.symm.sameSide hB_BA hA_BA)
      have hC_BF : ¬ OnLine C BF :=
        not_on_line_of_same_side (hAC_BF.symm.sameSide hB_BF hF_BF)
      have hB_AD : ¬ OnLine B AD := fun hB =>
        hD_BA (line_unique hABC.ne₁₂.symm hB hA_AD hB_BA hA_BA ▸ hD_AD)
      have hB_FC : ¬ OnLine B FC := fun hB =>
        hC_BF (line_unique hAC_BF.1 hB hF_FC hB_BF hF_BF ▸ hC_FC)
      have hBAD : Triangle B A D :=
        (Triangle.of_line hA_AD hD_AD hD.ne.symm hB_AD).cab
      have hBFC : Triangle B F C :=
        (Triangle.of_line hF_FC hC_FC hF.ne hB_FC).cab
      obtain ⟨hAD_FC, h4, -, -⟩ :=
        Prop4 hBAD hBFC
          ((len_symm B A).trans hAB_BF) hBD hABD
      -- Now the parallelogram BL is double of the triangle ABD, for they have the same base BD and
      -- are in the same parallels BD, AL. [I. 41]
      have h41a : quadArea X B D L = △ B A D + △ B A D := Prop41 hp hX
      -- And the square GB is double of the triangle FBC, for they again have the same base FB and
      -- are in the same parallels FB, GC. [I. 41]
      obtain ⟨GC, hC_GC, hA_GC, hG_GC⟩ := collinear_of_between hCAG
      have h41b : quadArea A B F G = △ B C F + △ B C F :=
        Prop41 hpsq ⟨GC, hA_GC, hG_GC, hC_GC⟩
      -- [But the doubles of equals are equal to one another.]
      have hdouble := CommonNotion2 h4 h4
      -- Therefore the parallelogram BL is also equal to the square GB.
      calc
        quadArea X B D L = △ B A D + △ B A D := h41a
        _ = △ B F C + △ B F C := hdouble
        _ = △ B C F + △ B C F := by rw [area_acb B F C]
        _ = quadArea A B F G := h41b.symm
    have h₁ : quadArea X B D L = quadArea A B F G :=
      half hA_AD hD_AD hF_FC hC_FC hABC hBD_BC hCBD hD hABFG hF hABFGpar hCAG hacB P₁.rotate.rotate.rotate hXLA
    -- Similarly, if AE, BK be joined, the parallelogram CL can also be proved equal to the
    -- square HC; therefore the whole square BDEC is equal to the two squares GB, HC. [C. N. 2]
    /- Postulate 1 joins AE and BK, E being across BC from A and K across AC from B. -/
    obtain ⟨AE, hA_AE, hE_AE⟩ := Postulate1 A E hE.ne.symm
    obtain ⟨BK, hB_BK, hK_BK⟩ := Postulate1 B K hK.ne.symm
    have h₂ : quadArea X C E L = quadArea A C K H :=
      half hA_AE hE_AE hK_BK hB_BK hABC.acb hCE_CB hBCE hE.swap hACKH hK hACKHpar hBAH hacC P₂.reverse hXLA
    have hwhole : quadArea B D E C = quadArea X B D L + quadArea X C E L := by
      rw [quadArea_add_of_parallelograms P₁ P₂ hBXC hDLE,
        P₁.quadArea_rotate₃, quadArea_reverse X C E L]
    have hequal := hwhole.trans (CommonNotion2 h₁ h₂)
    exact hequal
  -- And the square BDEC is described on BC, and the squares GB, HC on BA, AC.
  /- The described squares stand outward. If any given square stands inward, its area
     is still the same, by `Prop46.square_eq` on the same base. -/
  have hBC : quadArea B D E C = quadArea B D' E' C := by
    /- BC is the closing side of BDEC. Rotate both squares to compare that
       side (`Square.quadArea_rotate`). -/
    rw [hBDEC.rotate.rotate.rotate.quadArea_rotate, hsBC.rotate.rotate.rotate.quadArea_rotate]
    exact Prop46.square_eq hBDEC.rotate.rotate.rotate hsBC.rotate.rotate.rotate rfl
  have hBA : quadArea A B F' G' = quadArea A B F G :=
    Prop46.square_eq hsBA.rotate.rotate.rotate hABFG rfl
  have hCA : quadArea A C K' H' = quadArea A C K H :=
    Prop46.square_eq hsCA.rotate.rotate.rotate hACKH rfl
  -- Therefore the square on the side BC is equal to the squares on the sides BA, AC.
  -- Therefore etc.
  -- Q. E. D.
  exact hBC.trans (outward.trans (CommonNotion2 hBA hCA))

end Elements.BookI
