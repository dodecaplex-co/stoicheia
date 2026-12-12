import Elements.Figure.Basics
import Elements.BookI.Prop07

/-!
# Book I, Proposition 8

Euclid's text, in Heath's translation: [`heath/I/08.md`](../../heath/I/08.md).
Each of his sentences is a `--` comment, followed by the Lean that carries it out.

The triangle ABC is applied to DEF by the rule of superposition (`Tacit.superposition`): B on
E and C on F, because BC is equal to EF, on D's side of EF. The rule gives no point: to prove
the angles equal, it lets the proof suppose the corner where A comes down, Euclid's G, with
the sides and the angles of ABC kept. Then I.7 makes G coincide with D: G and D are on one
side of EF, each as far from E and from F as the other. So the angle BAC, kept as the angle
EGF, is the angle EDF.
-/

namespace Elements.BookI

open Tacit

/-- If two triangles have the two sides equal to two sides respectively, and have also the base
equal to the base, they will also have the angles equal which are contained by the equal
straight lines. -/
theorem Prop8 {A B C D E F : Point} (hABC : Triangle A B C) (hDEF : Triangle D E F)
    (hAB : ‖A B‖ = ‖D E‖) (hAC : ‖A C‖ = ‖D F‖) (hBC : ‖B C‖ = ‖E F‖) :
    ∠ B A C = ∠ E D F := by
  -- Let ABC, DEF be two triangles having the two sides AB, AC equal to the two sides DE, DF
  -- respectively, namely AB to DE, and AC to DF; and let them have the base BC equal to the
  -- base EF;
  /- To lay BC along EF we need the straight line EF itself (Postulate 1), and D off it, for
     the side on which A comes down. -/
  have hEF : E ≠ F := hDEF.ne₂₃
  obtain ⟨EF, hE_EF, hF_EF⟩ := Postulate1 E F hEF
  have hD_EF : ¬ OnLine D EF := fun hD => hDEF ⟨EF, hD, hE_EF, hF_EF⟩
  -- I say that the angle BAC is also equal to the angle EDF.
  -- For, if the triangle ABC be applied to the triangle DEF, and if the point B be placed on
  -- the point E and the straight line BC on EF,
  -- the point C will also coincide with F,
  -- because BC is equal to EF.
  /- The rule of superposition: EF is equal to BC, DE to AB and FD to CA, so we may act as though
     the triangle ABC, named from B as BCA, had been applied to the triangle DEF, named EFD, with
     B on E and C on F, on D's side of EF, and A at some G, its sides and angles kept. -/
  have hFD : ‖F D‖ = ‖C A‖ := (len_symm F D).trans (hAC.symm.trans (len_symm A C))
  refine superposition hABC.bca hE_EF hF_EF hD_EF hBC.symm hAB.symm (Or.inr hFD)
    fun G hGD_side hFG hGE _ hEGF _ _ => ?_
  -- Then, BC coinciding with EF,
  -- BA, AC will also coincide with ED, DF;
  /- The sides BA, AC have been laid down as EG, GF, and they are equal to ED, DF. -/
  have hGE_DE : ‖G E‖ = ‖D E‖ := hGE.trans hAB
  have hGF_DF : ‖G F‖ = ‖D F‖ := (len_symm G F).trans (hFG.trans ((len_symm C A).trans hAC))
  -- for, if the base BC coincides with the base EF, and the sides BA, AC do not coincide with
  -- ED, DF but fall beside them as EG, GF,
  -- then, given two straight lines constructed on a straight line (from its extremities) and
  -- meeting in a point, there will have been constructed on the same straight line (from its
  -- extremities), and on the same side of it, two other straight lines meeting in another
  -- point and equal to the former two respectively, namely each to that which has the same
  -- extremity with it.
  /- G and D are on the same side of EF: the rule put G there. -/
  have hGD_sideOf : SameSideOf G D E F := SameSideOf.of_line hEF hE_EF hF_EF hGD_side
  -- But they cannot be so constructed. [I. 7]
  -- Therefore it is not possible that, if the base BC be applied to the base EF, the sides BA,
  -- AC should not coincide with ED, DF;
  -- they will therefore coincide,
  /- I.7: two points on one side of EF, each as far from E and from F as the other, are one
     point. Our I.7 is stated positively, so Euclid's reduction to the impossible is this one
     step. -/
  have hGD : G = D := Prop7 hGD_sideOf hGE_DE hGF_DF
  -- so that the angle BAC will also coincide with the angle EDF, and will be equal to it.
  /- The angle BAC was kept as the angle EGF, and G is D (Common Notion 4). -/
  exact hEGF.symm.trans (CommonNotion4.angle rfl hGD rfl)
  -- If therefore etc.
  -- Q. E. D.

end Elements.BookI
