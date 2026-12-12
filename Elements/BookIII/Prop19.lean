import Elements.Figure.Basics
import Elements.BookIII.Squares
import Elements.BookI.Prop14
import Elements.BookIII.Prop18

/-!
# Book III, Proposition 19

Euclid's text, in Heath's translation: [`heath/III/19.md`](../../heath/III/19.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

The statement asks of A only that CA be at right angles to DE: A need not be on the circle,
and may lie across DE from the centre, which Euclid's figure does not draw. Where F and A are
on one side of DE the proof is his. For A across DE it is not: there I.14 puts F, C and A in
a straight line, and the route is labelled as Euclid's with that step changed.
-/

namespace Elements.BookIII

open Tacit

/-- If a straight line touch a circle, and from the point of contact a straight line be drawn at
right angles to the tangent, the centre of the circle will be on the straight line so drawn. -/
theorem Prop19 {A C D E : Point} {ABC : Circle} (hC : OnCircle C ABC) (hDE : Touches D E ABC)
    (hCDE : Collinear D E C) (hA : ¬ Collinear D E A)
    (hCA : ∀ P : Point, Collinear D E P → P ≠ C → ∠ A C P = ∟) :
    ∀ F : Point, Centre F ABC → Collinear A C F := by
  -- For let a straight line DE touch the circle ABC at the point C, and from C let CA be drawn
  -- at right angles to DE;
  obtain ⟨L, hD_L, hE_L⟩ := Postulate1 D E hDE.1
  have hC_L : OnLine C L := by
    obtain ⟨M, h1, h2, h3⟩ := hCDE
    exact (line_unique hDE.1 h1 h2 hD_L hE_L) ▸ h3
  have hA_L : ¬ OnLine A L := fun h => hA ⟨L, hD_L, hE_L, h⟩
  /- Euclid's E, in the angles FCE and ACE, is a point of DE other than C. Here it is
     `E₁`: E itself, or D when C is E. -/
  obtain ⟨E₁, hE₁_L, hE₁C⟩ : ∃ E₁ : Point, OnLine E₁ L ∧ E₁ ≠ C := by
    by_cases hCE : C = E
    · exact ⟨D, hD_L, fun e => hDE.1 (e.trans hCE)⟩
    · exact ⟨E, hE_L, Ne.symm hCE⟩
  -- I say that the centre of the circle is on AC.
  intro F hF
  -- For suppose it is not, but, if possible, let F be the centre,
  refine Classical.byContradiction fun hF_AC => ?_
  -- and let CF be joined.
  have hF_L : ¬ OnLine F L := fun h => hDE.not_inside ⟨L, hD_L, hE_L, h⟩ (centre_inside hF)
  -- Since a straight line DE touches the circle ABC,
  -- and FC has been joined from the centre to the point of contact,
  -- FC is perpendicular to DE; [III. 18]
  have h18 := Prop18 hF hC hDE hCDE
  -- therefore the angle FCE is right.
  have hFCE : ∠ F C E₁ = ∟ := h18 E₁ ⟨L, hD_L, hE_L, hE₁_L⟩ hE₁C
  -- But the angle ACE is also right;
  have hACE : ∠ A C E₁ = ∟ := hCA E₁ ⟨L, hD_L, hE_L, hE₁_L⟩ hE₁C
  -- therefore the angle FCE is equal to the angle ACE,
  have hFCE_ACE : ∠ F C E₁ = ∠ A C E₁ := hFCE.trans hACE.symm
  -- the less to the greater: which is impossible.
  /- In Euclid's figure F and A are on one side of DE. There one of the equal angles FCE,
     ACE would be a part of the other, so the equal angles put F on CA
     (`onRay_of_angle_eq`). -/
  have hFC : F ≠ C := fun e => hF_L (e ▸ hC_L)
  have hAC : A ≠ C := fun e => hA_L (e ▸ hC_L)
  by_cases hs : SameSide F A L
  · have hray : OnRay F C A :=
      onRay_of_angle_eq (SameSideOf.of_line hE₁C.symm hC_L hE₁_L hs)
        (by rw [angle_symm hE₁C hFC, angle_symm hE₁C hAC]; exact hFCE_ACE)
    obtain ⟨N, hC_N, hA_N, hF_N⟩ := hray.2.2.1
    exact hF_AC ⟨N, hA_N, hC_N, hF_N⟩
  · /- Our statement lets A lie across DE from the centre, a case Euclid's figure does not
       draw. There the two right angles FCE, ACE, on opposite sides of DE, put F, C and A
       in a straight line [I. 14], which Euclid does not use here. -/
    have hop : OppositeSidesOf F A E₁ C :=
      OppositeSidesOf.of_line hE₁C hE₁_L hC_L ⟨hF_L, hA_L, hs⟩
    obtain ⟨N, hF_N, hC_N, hA_N⟩ := collinear_of_between
      (BookI.Prop14 hop (by rw [angle_symm hE₁C hFC, angle_symm hE₁C hAC, hFCE, hACE]))
    exact hF_AC ⟨N, hA_N, hC_N, hF_N⟩
  -- Therefore F is not the centre of the circle ABC.
  -- Similarly we can prove that neither is any other point except a point on AC.
  -- Therefore etc.
  -- Q. E. D.

end Elements.BookIII
