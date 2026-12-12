import Elements.Figure.Basics
import Elements.BookI.Prop03

/-!
# Book I, Proposition 22

Euclid's text, in Heath's translation: [`heath/I/22.md`](../../heath/I/22.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Euclid names the three given straight lines by single letters, A, B, C. In Lean
they are the finite straight lines A₁A₂, B₁B₂, C₁C₂.

The statement says more than Euclid's, so that I.23 can use it as Euclid does:
the triangle KFG is put in a given place. Its corner F is a given point,
its side FG lies along the given ray from F through E, and K falls on the
side of FE where the given point P is. Euclid's straight line DE is then
set out through F, with D behind F and DF equal to A, and from there his
proof goes through as he writes it, but for KF and KG, which the Lean does not join.
-/

namespace Elements.BookI

open Tacit

/-- Out of three straight lines, which are equal to three given straight lines, to construct a
triangle: thus it is necessary that two of the straight lines taken together in any manner
should be greater than the remaining one. [I. 20] -/
theorem Prop22 {A₁ A₂ B₁ B₂ C₁ C₂ E F P : Point}
    (hAB : ‖C₁ C₂‖ < ‖A₁ A₂‖ + ‖B₁ B₂‖) (hAC : ‖B₁ B₂‖ < ‖A₁ A₂‖ + ‖C₁ C₂‖)
    (hBC : ‖A₁ A₂‖ < ‖B₁ B₂‖ + ‖C₁ C₂‖) (hFE : F ≠ E) (hP : ¬ Collinear F E P) :
    ∃ G K : Point, OnRay G F E ∧ SameSideOf K P F E ∧
      ‖K F‖ = ‖A₁ A₂‖ ∧ ‖F G‖ = ‖B₁ B₂‖ ∧ ‖G K‖ = ‖C₁ C₂‖ := by
  -- Let the three given straight lines be A, B, C, and of these let two taken together in any
  -- manner be greater than the remaining one,
  /- Straight lines, and so none of them is nothing (`Magnitude.ne_zero_of_triangle_lt`):
     each has two different ends, as I.3 will want. -/
  have hA : A₁ ≠ A₂ := fun e =>
    Magnitude.ne_zero_of_triangle_lt hAB hAC (by rw [e]; exact len_self A₂)
  have hB : B₁ ≠ B₂ := fun e =>
    Magnitude.ne_zero_of_triangle_lt (by rw [add_comm]; exact hAB) hBC
      (by rw [e]; exact len_self B₂)
  have hC : C₁ ≠ C₂ := fun e =>
    Magnitude.ne_zero_of_triangle_lt (by rw [add_comm]; exact hAC)
      (by rw [add_comm]; exact hBC) (by rw [e]; exact len_self C₂)
  -- namely A, B greater than C,
  have hAB_C : ‖C₁ C₂‖ < ‖A₁ A₂‖ + ‖B₁ B₂‖ := hAB
  -- A, C greater than B,
  have hAC_B : ‖B₁ B₂‖ < ‖A₁ A₂‖ + ‖C₁ C₂‖ := hAC
  -- and B, C greater than A;
  have hBC_A : ‖A₁ A₂‖ < ‖B₁ B₂‖ + ‖C₁ C₂‖ := hBC
  -- thus it is required to construct a triangle out of straight lines equal to A, B, C.
  -- Let there be set out a straight line DE, terminated at D but of infinite length in the
  -- direction of E,
  /- The straight line DE is the straight line through the given points F and E
     (`Triangle.side_line`, with P off it). Its end D is not given: it is set out behind F,
     at the distance A, in the next breath. -/
  obtain ⟨DE, hF_DE, hE_DE, hP_DE⟩ := Triangle.side_line hP
  -- and let DF be made equal to A, FG equal to B, and GH equal to C. [I. 3]
  /- Three times I.3, each time producing a straight line far enough to cut from
     (`Prop3.produced_any`): FD from EF produced beyond F, FG from DF produced beyond F,
     and GH from FG produced beyond G. So D, F, G, H lie in that order along DE, and G
     lies on the ray from F through E (`OnRay.of_between_between`). -/
  obtain ⟨D, hEFD, hFD⟩ := Prop3.produced_any hFE.symm hA
  have hDFE : Between D F E := between_symm hEFD
  obtain ⟨G, hDFG, hFG⟩ := Prop3.produced_any (ne_of_between hDFE) hB
  obtain ⟨H, hFGH, hGH⟩ := Prop3.produced_any (ne_of_between (between_symm hDFG)).symm hC
  have hD_DE : OnLine D DE := on_line_of_between (between_symm hDFE) hE_DE hF_DE
  have hG_DE : OnLine G DE := on_line_of_between hDFG hD_DE hF_DE
  have hG_ray : OnRay G F E := OnRay.of_between_between hDFE hDFG
  -- With centre F and distance FD let the circle DKL be described;
  obtain ⟨DKL, hF_DKL, hD_DKL⟩ := Postulate3 F D (ne_of_between hDFE).symm
  -- again, with centre G and distance GH let the circle KLH be described;
  obtain ⟨KLH, hG_KLH, hH_KLH⟩ := Postulate3 G H (ne_of_between (between_symm hFGH)).symm
  /- Euclid takes K where the circles cut one another, without a word on why they
     should. They do, because two of A, B, C taken together in any manner are
     greater than the remaining one (`CirclesMeet.of_triangle_ineq`: Heath's argument
     in Book Zero, closed by System E, Intersection 4). They cut one another on each
     side of DE, the straight line through their centres, and K is taken on P's side
     (System E, Intersections 8). -/
  have hmeet : CirclesMeet DKL KLH :=
    CirclesMeet.of_triangle_ineq hF_DKL hD_DKL hG_KLH hH_KLH
      (by rw [hGH, hFD, hFG]; exact hAB_C) (by rw [hGH, hFD, hFG]; exact hAC_B)
      (by rw [hGH, hFD, hFG]; exact hBC_A)
  obtain ⟨K, hK_DKL, hK_KLH, hKP⟩ :=
    circles_meet_same_side hmeet hF_DKL hG_KLH hF_DE hG_DE hP_DE
  -- and let KF, KG be joined;
  /- The Lean joins neither KF nor KG. The lengths
     below name the sides of the triangle KFG by their ends. -/
  -- I say that the triangle KFG has been constructed out of three straight lines equal to A,
  -- B, C.
  -- For, since the point F is the centre of the circle DKL,
  -- FD is equal to FK.
  have hFD_FK : ‖F D‖ = ‖F K‖ := Definition15 hF_DKL hD_DKL hK_DKL
  -- But FD is equal to A;
  have hFD_A : ‖F D‖ = ‖A₁ A₂‖ := hFD
  -- therefore KF is also equal to A.
  have hKF : ‖K F‖ = ‖A₁ A₂‖ := (len_symm K F).trans (CommonNotion1 hFD_FK.symm hFD_A.symm)
  -- Again, since the point G is the centre of the circle LKH,
  -- GH is equal to GK.
  have hGH_GK : ‖G H‖ = ‖G K‖ := Definition15 hG_KLH hH_KLH hK_KLH
  -- But GH is equal to C;
  have hGH_C : ‖G H‖ = ‖C₁ C₂‖ := hGH
  -- therefore KG is also equal to C.
  have hKG : ‖K G‖ = ‖C₁ C₂‖ := (len_symm K G).trans (CommonNotion1 hGH_GK.symm hGH_C.symm)
  -- And FG is also equal to B;
  have hFG_B : ‖F G‖ = ‖B₁ B₂‖ := hFG
  -- therefore the three straight lines KF, FG, GK are equal to the three straight lines A, B,
  -- C.
  have hGK : ‖G K‖ = ‖C₁ C₂‖ := (len_symm G K).trans hKG
  -- Therefore out of the three straight lines KF, FG, GK, which are equal to the three given
  -- straight lines A, B, C, the triangle KFG has been constructed.
  /- With FG along the given ray from F through E, and K on P's side of FE. -/
  exact ⟨G, K, hG_ray, SameSideOf.of_line hFE hF_DE hE_DE hKP, hKF, hFG_B, hGK⟩
  -- Q. E. F.

end Elements.BookI
