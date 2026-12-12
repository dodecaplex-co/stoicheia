import Elements.Figure.Basics
import Elements.BookIII.Squares
import Elements.BookIII.Prop01
import Elements.BookI.Prop05
import Elements.BookI.Prop12
import Elements.BookI.Prop13
import Elements.BookI.Prop17
import Elements.BookI.Prop19
import Elements.BookI.Helpers
import Elements.BookI.Prop08
import Elements.BookI.Prop11
import Elements.BookI.Prop23
import Elements.BookIII.MixedAngles

/-!
# Book III, Proposition 16

Euclid's text, in Heath's translation: [`heath/III/16.md`](../../heath/III/16.md).
Below, each of Euclid's sentences is a `--` comment, and the Lean beneath carries it
out, with one exception. The sentences on the angle of the semicircle and the
remaining, horn-like angle, each contained by a straight line and a circumference,
have no Lean beneath them: the theorem states the straight line's two parts, and the
angle clause is proved after it, by the companions `Prop16.semicircle`,
`Prop16.remaining` and `Prop16.acute`, where each of those angles is a mixed angle
(`MixedAngle`), compared with rectilineal angles near A. They follow Euclid's reductio,
in the steps `Prop16.semicircle_gt` and `Prop16.horn_lt`: were the angle of the
semicircle not to exceed an acute angle BAF, or the remaining angle not to fall short of
an acute angle EAF, the straight line AF would be interposed between AE and the
circumference, no point of it within the circle; but the second part puts a point of AF
within the circle. The work of "a straight line will be interposed" is done by the steps
that start from such a point G (`Prop16.semicircle_gt_of_inside`,
`Prop16.horn_lt_of_inside`): near A the acute angle lies within the angle of the
semicircle, and the remaining angle within the acute angle, each with room to spare. The
Porism is proved after the theorem, as `Prop16.porism`; the steps of the companions
follow it, and after the companions III.16 at any point of a circle (`Prop16.tangent_parts`).

Euclid's AB is a diameter. The statement and its companions ask of B only that the centre D
lie between A and B, so B need not be on the circle: they claim no less than he does.

One step of the theorem's proof is not Euclid's. His straight line at right angles to the
diameter makes both its angles with it right [I. Def. 10]; the statement gives one, the angle
BAE, and concludes for every point of the straight line AE. For the points beyond A from E
the right angle is earned from the adjacent one by I.13 (`right_of_onLine`), and the route is
labelled as Euclid's with that step changed.
-/

namespace Elements.BookIII

open Tacit

/-- The straight line drawn at right angles to the diameter of a circle from its extremity will fall
outside the circle, and into the space between the straight line and the circumference another
straight line cannot be interposed; further the angle of the semicircle is greater, and the
remaining angle less, than any acute rectilineal angle. -/
theorem Prop16 {A B D E : Point} {ABC : Circle} (hD : Centre D ABC) (hA : OnCircle A ABC)
    (hADB : Between A D B) (hE : ¬ Collinear A B E) (hBAE : ∠ B A E = ∟) :
    (∀ P : Point, Collinear A E P → P ≠ A → OutsideCircle P ABC) ∧
    (∀ F : Point, ¬ Collinear A E F → ∃ G : Point, Collinear A F G ∧ InsideCircle G ABC) := by
  -- Let ABC be a circle about D as centre and AB as diameter;
  have hABE : Triangle A B E := hE
  have hDAE : ∠ D A E = ∟ := by
    rw [angle_onRay_left (OnRay.of_between hADB) hABE.ne₁₃.symm]; exact hBAE
  have hDAE' : Triangle D A E := by
    obtain ⟨L, hA_L, hB_L⟩ := Postulate1 A B hABE.ne₁₂
    have hD_L : OnLine D L := on_line_of_between_ends hADB hA_L hB_L
    exact (Triangle.of_line hA_L hD_L (ne_of_between hADB) (hABE.off_line hA_L hB_L)).bac
  obtain ⟨L, hA_L, hE_L⟩ := Postulate1 A E hDAE'.ne₂₃
  have hD_L : ¬ OnLine D L := hDAE'.bca.off_line hA_L hE_L
  /- Every point of AE but A makes a right angle with AD: on E's ray the angle
     is unchanged; beyond A its adjacent angle is right (I.13, `right_of_onLine`). Euclid
     has both right as supposed; this is the one step that is not his. -/
  have hright : ∀ {P : Point}, OnLine P L → P ≠ A → ∠ D A P = ∟ := fun hP_L hPA =>
    right_of_onLine hA_L hE_L hP_L hDAE'.ne₂₃ hPA hD_L hDAE
  -- I say that the straight line drawn from A at right angles to AB from its extremity will
  -- fall outside the circle.
  refine ⟨fun P hP hPA => ?_, fun F hF => ?_⟩
  · have hP_L : OnLine P L := by
      obtain ⟨M, h1, h2, h3⟩ := hP
      exact (line_unique hDAE'.ne₂₃ h1 h2 hA_L hE_L) ▸ h3
    -- For suppose it does not, but, if possible, let it fall within as CA, and let DC be joined.
    have key : ∀ C : Point, OnLine C L → C ≠ A → ¬ OnCircle C ABC := by
      intro C hC_L hCA hC
      have hACD : Triangle A C D := Triangle.of_line hA_L hC_L hCA.symm hD_L
      -- Since DA is equal to DC,
      have hDADC : ‖D A‖ = ‖D C‖ := Definition15 hD hA hC
      -- the angle DAC is also equal to the angle ACD. [I. 5]
      have h5 : ∠ D A C = ∠ A C D := by
        rw [BookI.Prop5.base hACD.cab hDADC]; exact angle_symm hACD.ne₂₃.symm hACD.ne₁₂
      -- But the angle DAC is right;
      have hDAC : ∠ D A C = ∟ := hright hC_L hCA
      -- therefore the angle ACD is also right:
      have hACD' : ∠ A C D = ∟ := h5 ▸ hDAC
      -- thus, in the triangle ACD, the two angles DAC, ACD are equal to two right angles: which is
      -- impossible. [I. 17]
      have h17 := (BookI.Prop17 hACD).2.2
      rw [hDAC, hACD'] at h17
      exact lt_irrefl _ h17
    -- Therefore the straight line drawn from the point A at right angles to BA will not fall
    -- within the circle.
    have hin : ¬ InsideCircle P ABC := by
      intro hin
      obtain ⟨C, hC, hC_L, hCPA⟩ := line_circle_beyond hin hP_L hA_L hPA.symm
      exact key C hC_L (ne_of_between_ends hCPA) hC
    -- Similarly we can prove that neither will it fall on the circumference;
    have hon : ¬ OnCircle P ABC := key P hP_L hPA
    -- therefore it will fall outside.
    exact ⟨hin, hon⟩
  -- Let it fall as AE;
  -- I say next that into the space between the straight line AE and the circumference CHA
  -- another straight line cannot be interposed.
  -- For, if possible, let another straight line be so interposed, as FA, and let DG be drawn
  -- from the point D perpendicular to FA.
  · refine Classical.byContradiction fun hFA => ?_
    have hAF : A ≠ F := by
      rintro rfl
      exact hF ⟨L, hA_L, hE_L, hA_L⟩
    /- If AF passes through the centre, D itself is already within the circle. -/
    have hDF : ¬ Collinear A F D := fun h => hFA ⟨D, h, centre_inside hD⟩
    /- Heath gives no reference for drawing this perpendicular: it is I.12. -/
    obtain ⟨G, hG, hDG⟩ := BookI.Prop12 hAF hDF
    have hDAF : Triangle D A F := fun ⟨M, h1, h2, h3⟩ => hDF ⟨M, h2, h3, h1⟩
    /- Were G to be A, AF would be at right angles to AD at A, as AE is; but at A only
       one straight line is at right angles to AD, as in III.1 (`Prop1.perpendicular`). -/
    have hGA : G ≠ A := by
      rintro rfl
      obtain ⟨M, h1, h2⟩ := Postulate1 G F hAF
      exact hF (Prop1.perpendicular hDAE' hDAF hDAE (hDG F ⟨M, h1, h2, h2⟩ hAF.symm))
    obtain ⟨M, hA_M, hF_M, hG_M⟩ := hG
    have hD_M : ¬ OnLine D M := fun hD => hDF ⟨M, hA_M, hF_M, hD⟩
    have hDGA : Triangle D G A := (Triangle.of_line hG_M hA_M hGA hD_M).bca.bca
    -- Then, since the angle AGD is right,
    have hDGA' : ∠ D G A = ∟ := hDG A ⟨M, hA_M, hF_M, hA_M⟩ hGA.symm
    -- and the angle DAG is less than a right angle,
    have h17 := (BookI.Prop17 hDGA).1
    rw [hDGA'] at h17
    have hGAD : ∠ G A D < ∟ := Magnitude.lt_of_add_lt_add_left h17
    -- AD is greater than DG. [I. 19]
    have h19 : ‖D G‖ < ‖D A‖ := BookI.Prop19 hDGA (hDGA' ▸ hGAD)
    -- But DA is equal to DH;
    /- DA itself is a radius, equal to DH by Definition I.15. Comparing DG with DA
       therefore puts G within the circle, contradicting the supposed interposition. -/
    -- therefore DH is greater than DG, the less than the greater: which is impossible.
    exact hFA ⟨G, ⟨M, hA_M, hF_M, hG_M⟩, inside_of_len_lt hD hA h19⟩
  -- Therefore another straight line cannot be interposed into the space between the straight
  -- line and the circumference.
  /- The angle clauses below are proved after the theorem, by the companions
     `Prop16.semicircle` and `Prop16.remaining`, with Euclid's reductio in their steps
     `Prop16.semicircle_gt` and `Prop16.horn_lt`: an acute angle that the angle of the
     semicircle does not exceed, or that the remaining angle does not fall short of, would
     leave its straight line AF with no point within the circle, interposed between AE and
     the circumference; and the second part above says that it cannot be. -/
  -- I say further that the angle of the semicircle contained by the straight line BA and the
  -- circumference CHA is greater than any acute rectilineal angle,
  -- and the remaining angle contained by the circumference CHA and the straight line AE is
  -- less than any acute rectilineal angle.
  -- For, if there is any rectilineal angle greater than the angle contained by the straight
  -- line BA and the circumference CHA, and any rectilineal angle less than the angle contained
  -- by the circumference CHA and the straight line AE, then into the space between the
  -- circumference and the straight line AE a straight line will be interposed such as will
  -- make an angle contained by straight lines which is greater than the angle contained by the
  -- straight line BA and the circumference CHA, and another angle contained by straight lines
  -- which is less than the angle contained by the circumference CHA and the straight line AE.
  -- But such a straight line cannot be interposed;
  -- therefore there will not be any acute angle contained by straight lines which is greater
  -- than the angle contained by the straight line BA and the circumference CHA, nor yet any
  -- acute angle contained by straight lines which is less than the angle contained by the
  -- circumference CHA and the straight line AE.—
  /- The Porism is proved below, as `Prop16.porism`. -/
  -- PORISM. From this it is manifest that the straight line drawn at right angles to the
  -- diameter of a circle from its extremity touches the circle.
  -- Q. E. D.

/-- The Porism to III.16: "the straight line drawn at right angles to the diameter of a
circle from its extremity touches the circle." The diameter through A is the
straight line AD, D the centre, and AE is drawn at right angles to it. III.17,
III.33, III.34 and III.37 cite it, and Book IV after them. -/
theorem Prop16.porism {A D E : Point} {ABC : Circle} (hD : Centre D ABC) (hA : OnCircle A ABC)
    (hE : ¬ Collinear D A E) (hDAE : ∠ D A E = ∟) :
    Touches A E ABC := by
  have hDAE' : Triangle D A E := hE
  obtain ⟨B, hADB⟩ := produce hDAE'.ne₁₂.symm
  have hBAE : ∠ B A E = ∟ := by
    rw [← angle_onRay_left (OnRay.of_between hADB) hDAE'.ne₂₃.symm]; exact hDAE
  have hABE : ¬ Collinear A B E := by
    obtain ⟨L, hA_L, hD_L⟩ := Postulate1 A D hDAE'.ne₁₂.symm
    have hB_L : OnLine B L := on_line_of_between hADB hA_L hD_L
    exact Triangle.of_line hA_L hB_L (ne_of_between_ends hADB) (hDAE'.bac.off_line hA_L hD_L)
  have h := (Prop16 hD hA hADB hABE hBAE).1
  refine ⟨hDAE'.ne₂₃, fun L hA_L hE_L => ⟨⟨A, hA_L, hA⟩, ?_⟩⟩
  rintro ⟨X, Y, hXY, hX_L, hX, hY_L, hY⟩
  by_cases hXA : X = A
  · subst hXA
    exact (h Y ⟨L, hX_L, hE_L, hY_L⟩ (Ne.symm hXY)).2 hY
  · exact (h X ⟨L, hA_L, hE_L, hX_L⟩ hXA).2 hX

/-! ## The angles of the last clause

In Heath's letters: the circle ABC about D, AB along a diameter from A (D between A and B; B
need not be on the circle), AE at right angles to it at A.
The angle of the semicircle is `MixedAngle.ofSegment A B ABC E`, contained by the straight
line BA and the circumference on E's side, which is Heath's CHA; the remaining angle is
`MixedAngle.ofContact A E ABC B`, contained by that circumference and the straight line AE.
The steps take the theorem's two parts as hypotheses (`Prop16.Outside`,
`Prop16.FallsWithin`), and the companions take them from the theorem. The steps that carry
the work of Euclid's "a straight line will be interposed" take, in place of the second part,
a point G of the straight line AF within the circle, so that the reductio can use the second
part once, where Euclid does. -/

/-- III.16's first part, for the circle `α` at A: every point of the straight line AE but A
is without the circle. -/
def Prop16.Outside (A E : Point) (α : Circle) : Prop :=
  ∀ P : Point, Collinear A E P → P ≠ A → OutsideCircle P α

/-- III.16's second part, for the circle `α` at A: every other straight line AF through A
falls within the circle, at some point G. -/
def Prop16.FallsWithin (A E : Point) (α : Circle) : Prop :=
  ∀ F : Point, ¬ Collinear A E F → ∃ G : Point, Collinear A F G ∧ InsideCircle G α

/-- The straight line AE of III.16's first part has two ends: were E the point A, every
straight line through A would be AE, and a point K within the circle would be without it. -/
theorem Prop16.Outside.ne {A E K : Point} {α : Circle} (hA : OnCircle A α)
    (hK : InsideCircle K α) (hAE_out : Outside A E α) : A ≠ E := by
  intro e
  subst e
  have hAK : A ≠ K := fun e => inside_not_on (e ▸ hK) hA
  obtain ⟨L, hA_L, hK_L⟩ := Postulate1 A K hAK
  exact (hAE_out K ⟨L, hA_L, hA_L, hK_L⟩ hAK.symm).1 hK

/-- The points of the ray AE are without the circle: III.16's first part. -/
theorem Prop16.outside_of_onRay {A E : Point} {α : Circle} (hAE_out : Outside A E α) :
    ∀ P : Point, OnRay P A E → OutsideCircle P α :=
  fun P hP => hAE_out P hP.2.2.1 hP.2.1

/-- **The circle lies on one side of the straight line AE.** Under III.16's first part, every
point within the circle, or on it other than A, is on the side of AE of any point K within
the circle: a point on AE, or across it, would put a point of AE within the circle, on the
way to K (System E, Intersection 1; III.2, as `InsideCircle.of_between` gives it). -/
theorem Prop16.sameSideOf_of_inside {A E K Q : Point} {α : Circle}
    (hA : OnCircle A α) (hAE_out : Prop16.Outside A E α)
    (hK : InsideCircle K α) (hQ : InsideCircle Q α ∨ OnCircle Q α) (hQA : Q ≠ A) :
    SameSideOf Q K A E := by
  have hAE : A ≠ E := Prop16.Outside.ne hA hK hAE_out
  obtain ⟨L, hA_L, hE_L⟩ := Postulate1 A E hAE
  have hoff : ∀ X : Point, InsideCircle X α → ¬ OnLine X L := fun X hX hX_L =>
    (hAE_out X ⟨L, hA_L, hE_L, hX_L⟩ (fun e => inside_not_on (e ▸ hX) hA)).1 hX
  have hQ_L : ¬ OnLine Q L := by
    intro hQ_L
    have hout := hAE_out Q ⟨L, hA_L, hE_L, hQ_L⟩ hQA
    rcases hQ with h | h
    · exact hout.1 h
    · exact hout.2 h
  refine SameSideOf.of_line hAE hA_L hE_L ?_
  refine Classical.byContradiction fun hs => ?_
  obtain ⟨X, hX_L, hQXK⟩ := OppositeSides.exists_between ⟨hQ_L, hoff K hK, hs⟩
  exact hoff X (InsideCircle.of_between hQ (Or.inl hK) hQXK) hX_L

/-- The points within the circle are on B's side of AE: on the centre's side
(`Prop16.sameSideOf_of_inside`), which is B's, since D is between A and B. -/
theorem Prop16.inside_sameSideOf {A B D E Q : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hAE_out : Outside A E ABC) (hQ : InsideCircle Q ABC) : SameSideOf Q B A E :=
  (sameSideOf_of_inside hA hAE_out (centre_inside hD) (Or.inl hQ)
    (fun e => inside_not_on (e ▸ hQ) hA)).trans
    (SameSideOf.of_onRay (OnRay.of_between hADB)
      (sameSideOf_self (show Triangle A B E from hE).acb))

/-- **A straight line with a point within the circle, near A.** For a point F within the
angle EAB, and a point G of the straight line AF within the circle, some circle about A
holds no point within the angle FAB, nor on the ray AF, that is not within the circle. G is
on F's side of A, since the circle lies on B's side of AE; and near A the angle GAD lies
within the circle (`near_inside_of_angle`). So a straight line AF that is not interposed
between AE and the circumference has, near A, the whole angle FAB within the circle: the
fact Euclid's "a straight line will be interposed" turns on. -/
theorem Prop16.near_inside_of {A B D E F G : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hAE_out : Outside A E ABC) (hF : WithinAngle E A B F) (hG : Collinear A F G)
    (hGα : InsideCircle G ABC) :
    LocallyWithin A (fun P => WithinAngle F A B P ∨ OnRay P A F)
      (fun P => InsideCircle P ABC) := by
  have hGA : G ≠ A := fun e => inside_not_on (e ▸ hGα) hA
  have hGB : SameSideOf G B A E := inside_sameSideOf hD hA hADB hE hAE_out hGα
  have hGray : OnRay G A F := OnRay.of_sameSideOf (hGB.trans hF.1.symm) hG hGA
  have hDray : OnRay D A B := OnRay.of_between hADB
  have hGE : SameSideOf G E A B := SameSideOf.of_onRay hGray hF.2
  obtain ⟨L, hA_L, hB_L⟩ := Postulate1 A B hDray.1
  have hD_L : OnLine D L := hDray.onLine hA_L hB_L
  have hG_L : ¬ OnLine G L := not_on_line_of_same_side (hGE.sameSide hA_L hB_L)
  have hGAD : Triangle G A D := (Triangle.of_line hA_L hD_L hDray.2.1.symm hG_L).cab
  obtain ⟨γ, hγ, hnear⟩ :=
    near_inside_of_angle (Or.inr hA) (Or.inl hGα) (Or.inl (centre_inside hD)) hGAD
  refine ⟨γ, hγ, fun P hPγ hP => hnear P hPγ ?_⟩
  rcases hP with hW | hR
  · exact Or.inl ((WithinAngle.congr hGray hDray).2 hW)
  · exact Or.inr (Or.inl (OnRay.of_same_ray hR hGray))

/-- **No straight line between, near A.** For a point F within the angle EAB, some circle
about A holds no point within the angle FAB, nor on the ray AF, that is not within the
circle. This is III.16's second part made local: the straight line AF falls within the circle
at some G (`Prop16.near_inside_of`). -/
theorem Prop16.near_inside {A B D E F : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hAE_out : Outside A E ABC) (hAE_in : FallsWithin A E ABC) (hF : WithinAngle E A B F) :
    LocallyWithin A (fun P => WithinAngle F A B P ∨ OnRay P A F)
      (fun P => InsideCircle P ABC) := by
  obtain ⟨G, hG, hGα⟩ := hAE_in F hF.1.triangle
  exact near_inside_of hD hA hADB hE hAE_out hF hG hGα

/-- **The horn-like angle is something.** Every circle about A, however small, holds a whole
circle within the remaining angle: within the angle EAB and without the circle. The points
of AB near A are within the circle, every point of AE but A is without it, and the
circumference crosses between them (`near_across`). -/
theorem Prop16.horn_nearVertex {A B D E : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hAE_out : Outside A E ABC) :
    NearVertexOpen A (MixedAngle.ofContact A E ABC B).region :=
  (near_across (show Triangle A B E from hE).bac
    (near_inside_of_onRay hA (OnRay.of_between hADB) (Or.inl (centre_inside hD)))
    (outside_of_onRay hAE_out)).2.mono fun _ hP =>
      MixedAngle.region_of_contact.2 ⟨WithinAngle.comm.1 hP.1, hP.2⟩



/-- **The horn lies within the angle EAF near A, when AF has a point within the circle.**
For a point F within the angle EAB, and a point G of the straight line AF within the circle,
near A a point of the remaining angle cannot be on AF or beyond it, for there the points are
within the circle (`Prop16.near_inside_of`). -/
theorem Prop16.horn_within_of {A B D E F G : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hAE_out : Outside A E ABC) (hFw : WithinAngle E A B F) (hG : Collinear A F G)
    (hGα : InsideCircle G ABC) :
    LocallyWithin A (MixedAngle.ofContact A E ABC B).region (WithinAngle E A F) := by
  have hF : SameSideOf F B A E := hFw.1
  obtain ⟨γ₀, hγ₀, hnear⟩ := near_inside_of hD hA hADB hE hAE_out hFw hG hGα
  refine ⟨γ₀, hγ₀, fun P hPγ hP => ?_⟩
  obtain ⟨hW, hout⟩ := MixedAngle.region_of_contact.1 hP
  have hPF : SameSideOf P F A E := hW.1.trans hF.symm
  refine ⟨hPF, ?_⟩
  have hAF : A ≠ F := hF.triangle.ne₁₃
  obtain ⟨M, hA_M, hF_M⟩ := Postulate1 A F hAF
  have hE_M : ¬ OnLine E M := fun h => hF.triangle ⟨M, hA_M, h, hF_M⟩
  have hB_M : ¬ OnLine B M := fun h => hFw.2.triangle ⟨M, hA_M, h, hF_M⟩
  have hPA : P ≠ A := hW.1.triangle.ne₁₃.symm
  by_cases hP_M : OnLine P M
  · exact absurd (hnear P hPγ (Or.inr (OnRay.of_sameSideOf hPF ⟨M, hA_M, hF_M, hP_M⟩ hPA)))
      hout.1
  have hEB_M : ¬ SameSide E B M := fun h =>
    hFw.not_sameSideOf (SameSideOf.of_line hAF hA_M hF_M h)
  rcases same_side_or hE_M hB_M hP_M hEB_M with h | h
  · exact SameSideOf.of_line hAF hA_M hF_M (same_side_symm h)
  · exact absurd (hnear P hPγ (Or.inl ⟨SameSideOf.of_line hAF hA_M hF_M (same_side_symm h),
      hW.2.trans hFw.2.symm⟩)) hout.1

/-- **The horn lies within every angle EAF near A.** For a point F within the angle EAB, the
straight line AF falls within the circle at some G, by III.16's second part, and near A a
point of the remaining angle cannot be on AF or beyond it (`Prop16.horn_within_of`). -/
theorem Prop16.horn_within {A B D E F : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hAE_out : Outside A E ABC) (hAE_in : FallsWithin A E ABC) (hFw : WithinAngle E A B F) :
    LocallyWithin A (MixedAngle.ofContact A E ABC B).region (WithinAngle E A F) := by
  obtain ⟨G, hG, hGα⟩ := hAE_in F hFw.1.triangle
  exact horn_within_of hD hA hADB hE hAE_out hFw hG hGα

/-- **The angle of contact does not depend on the straight line that names its branch**, in
III.16's figure, where AE is at right angles to the diameter AB. For any point B′ on B's side
of AE, that is, any straight line AB′ from A into the circle, the angle of contact named by
B′ is locally equal to the one named by the diameter. If B′ is on the ray AB, the regions are
the same. If it is within the angle EAB, the one region lies within the other, and the rest,
between AB′ and AB, is within the circle near A. If it is on the other side of AB, the same
holds with AE produced beyond A to E′, which is at right angles to AB as well. -/
theorem Prop16.horn_locallyEqual {A B B' D E : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hAE_out : Outside A E ABC) (hAE_in : FallsWithin A E ABC) (hB' : SameSideOf B' B A E) :
    LocallyEqual A (MixedAngle.ofContact A E ABC B).region
      (MixedAngle.ofContact A E ABC B').region := by
  have hABE : Triangle A B E := hE
  have hAB : A ≠ B := hABE.ne₁₂
  have hAE : A ≠ E := hABE.ne₁₃
  have hB'A : B' ≠ A := hB'.triangle.ne₁₃.symm
  obtain ⟨L, hA_L, hB_L⟩ := Postulate1 A B hAB
  have hE_L : ¬ OnLine E L := hABE.off_line hA_L hB_L
  by_cases hB'_L : OnLine B' L
  · /- B′ on the ray AB. -/
    have hray : OnRay B' A B := OnRay.of_sameSideOf hB' ⟨L, hA_L, hB_L, hB'_L⟩ hB'A
    exact LocallyEqual.of_iff fun P =>
      (MixedAngle.of_contact_congr (P := P) (α := ABC) (OnRay.self hAE) hray).symm
  by_cases hs : SameSide B' E L
  · /- B′ within the angle EAB. -/
    have hFw : WithinAngle E A B B' := ⟨hB', SameSideOf.of_line hAB hA_L hB_L hs⟩
    obtain ⟨γ₀, hγ₀⟩ := exists_circle_about A
    obtain ⟨γ, hγ, hW⟩ := horn_within hD hA hADB hE hAE_out hAE_in hFw
    exact ⟨⟨γ, hγ, fun P hPγ hP => MixedAngle.region_of_contact.2
        ⟨hW P hPγ hP, (MixedAngle.region_of_contact.1 hP).2⟩⟩,
      ⟨γ₀, hγ₀, fun P _ hP => MixedAngle.region_of_contact.2
        ⟨WithinAngle.mono_left hFw (MixedAngle.region_of_contact.1 hP).1,
          (MixedAngle.region_of_contact.1 hP).2⟩⟩⟩
  /- B′ on the other side of AB from E: AE is produced beyond A to E′. -/
  have hopp : OppositeSidesOf B' E A B :=
    OppositeSidesOf.of_line hAB hA_L hB_L ⟨hB'_L, hE_L, hs⟩
  obtain ⟨E', hEAE'⟩ := produce hAE.symm
  have hEE'_AB : OppositeSidesOf E E' A B := (OppositeSidesOf.of_between hABE.bac hEAE').swap
  have hB'E' : SameSideOf B' E' A B := OppositeSidesOf.sameSideOf hopp.symm hEE'_AB
  have hABE' : ¬ Collinear A B E' := hB'E'.symm.triangle
  have hAE' : A ≠ E' := (ne_of_between (between_symm hEAE')).symm
  obtain ⟨M, hE_M, hA_M⟩ := Postulate1 E A hAE.symm
  have hE'_M : OnLine E' M := on_line_of_between hEAE' hE_M hA_M
  have hcol : Collinear A E E' := ⟨M, hA_M, hE_M, hE'_M⟩
  have hcol' : Collinear A E' E := ⟨M, hA_M, hE'_M, hE_M⟩
  /- III.16's two parts hold for AE′, which is the straight line AE. -/
  have hAE'_out : Outside A E' ABC :=
    fun P hP hPA => hAE_out P (Collinear.change_point hAE' hcol' hP) hPA
  have hAE'_in : FallsWithin A E' ABC :=
    fun F hF => hAE_in F fun h => hF (Collinear.change_point hAE hcol h)
  have hFw' : WithinAngle E' A B B' :=
    ⟨(sameSideOf_congr_collinear hAE hAE'.symm hcol).2 hB', hB'E'⟩
  obtain ⟨γ₁, hγ₁, hnear₁⟩ := near_inside hD hA hADB hABE' hAE'_out hAE'_in hFw'
  have hDray : OnRay D A B := OnRay.of_between hADB
  obtain ⟨γ₂, hγ₂, hnear₂⟩ :=
    near_inside_of_ray hA (Or.inl (centre_inside hD)) hDray.2.1.symm
  obtain ⟨γ, hγ, hboth⟩ := exists_inside_both hγ₁ hγ₂
  /- E and B are on one side of AB′: AB′ separates E′ from B, and E from E′. -/
  have hAB'B : Triangle A B' B := by
    rintro ⟨N, hA_N, hB'_N, hB_N⟩
    exact hB'_L (onLine_of_collinear hAB ⟨N, hA_N, hB_N, hB'_N⟩ hA_L hB_L)
  have hEE'_AB' : OppositeSidesOf E E' A B' :=
    (OppositeSidesOf.of_between hB'.triangle.cab hEAE').swap
  have hE'B : OppositeSidesOf E' B A B' := by
    obtain ⟨N, hA_N, hB'_N⟩ := Postulate1 A B' hB'A.symm
    exact OppositeSidesOf.of_line hB'A.symm hA_N hB'_N
      ⟨(hEE'_AB'.oppositeSides hA_N hB'_N).2.1, hAB'B.off_line hA_N hB'_N,
        fun h => hFw'.not_sameSideOf (SameSideOf.of_line hB'A.symm hA_N hB'_N h)⟩
  have hEB : SameSideOf E B A B' := OppositeSidesOf.sameSideOf hEE'_AB'.symm hE'B
  have hBin : WithinAngle E A B' B := ⟨hB'.symm, hEB.symm⟩
  refine ⟨⟨γ, hγ, fun P _ hP => ?_⟩, ⟨γ, hγ, fun P hPγ hP => ?_⟩⟩
  · obtain ⟨hW, hout⟩ := MixedAngle.region_of_contact.1 hP
    exact MixedAngle.region_of_contact.2 ⟨WithinAngle.mono_left hBin hW, hout⟩
  · obtain ⟨hW, hout⟩ := MixedAngle.region_of_contact.1 hP
    have hPB : SameSideOf P B A E := hW.1.trans hB'
    have hPA : P ≠ A := hW.1.triangle.ne₁₃.symm
    refine MixedAngle.region_of_contact.2 ⟨⟨hPB, ?_⟩, hout⟩
    by_cases hP_L : OnLine P L
    · exact absurd (hnear₂ P (hboth P hPγ).2
        (OnRay.of_same_ray (OnRay.of_sameSideOf hPB ⟨L, hA_L, hB_L, hP_L⟩ hPA) hDray)) hout.1
    by_cases hsP : SameSide P E L
    · exact SameSideOf.of_line hAB hA_L hB_L hsP
    · exfalso
      have hPE : OppositeSidesOf E P A B :=
        OppositeSidesOf.of_line hAB hA_L hB_L ⟨hE_L, hP_L, fun h => hsP (same_side_symm h)⟩
      have hPB' : SameSideOf P B' A B := OppositeSidesOf.sameSideOf hPE hopp.symm
      exact hout.1 (hnear₁ P (hboth P hPγ).1 (Or.inl ⟨hW.2.trans hEB, hPB'⟩))


/-- **A straight line not interposed makes the angle of the semicircle exceed BAF.** For F on
E's side of the diameter AB with the angle BAF acute, and a point G of the straight line AF
within the circle: near A the angle BAF lies within the circle (`Prop16.near_inside_of`), and
every circle about A holds whole circles within the circle and within the angle FAE, which
are in the angle of the semicircle and not in BAF. This is the step Euclid asserts without
argument in his reductio, turned about: an acute angle BAF that the angle of the semicircle
did not exceed would have its straight line AF interposed between AE and the circumference,
no point of it within the circle. -/
theorem Prop16.semicircle_gt_of_inside {A B D E F G : Point} {ABC : Circle}
    (hD : Centre D ABC) (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hBAE : ∠ B A E = ∟) (hAE_out : Outside A E ABC) (hF : SameSideOf F E A B)
    (hBAF : ∠ B A F < ∟) (hG : Collinear A F G) (hGα : InsideCircle G ABC) :
    (MixedAngle.ofSegment A B ABC E).Exceeds B F := by
  refine ⟨hF.triangle.bac, ?_⟩
  show LocallyLess A (WithinAngle B A F) (MixedAngle.ofSegment A B ABC E).region
  have hlt : ∠ B A F < ∠ B A E := by rw [hBAE]; exact hBAF
  have hFw : WithinAngle E A B F := ⟨sameSideOf_of_angle_lt hF hlt, hF⟩
  obtain ⟨γ₀, hγ₀, hnear⟩ := near_inside_of hD hA hADB hE hAE_out hFw hG hGα
  refine ⟨⟨γ₀, hγ₀, fun P hPγ hP => MixedAngle.region_of_segment.2
    ⟨hP.1.trans hF, hnear P hPγ (Or.inl (WithinAngle.comm.1 hP))⟩⟩, ?_⟩
  refine (near_across hFw.1.triangle.cab ⟨γ₀, hγ₀, fun P hP hPF => hnear P hP (Or.inr hPF)⟩
    (outside_of_onRay hAE_out)).1.mono fun P hP => ?_
  obtain ⟨hPw, hPα⟩ := hP
  refine ⟨MixedAngle.region_of_segment.2
    ⟨(WithinAngle.mono_left hFw (WithinAngle.comm.1 hPw)).2, hPα⟩, fun h' => ?_⟩
  exact hFw.not_sameSideOf (hPw.1.symm.trans h'.2)

/-- **The angle of the semicircle exceeds the acute angle BAF**, by Euclid's reductio. For F
on E's side of the diameter AB with the angle BAF acute, suppose the angle of the semicircle
does not exceed the angle BAF. Then the straight line AF is interposed between AE and the
circumference: no point of it is within the circle, for a point within would make the angle
of the semicircle exceed BAF (`Prop16.semicircle_gt_of_inside`). But such a straight line
cannot be interposed: AF is not AE, F being on the circle's side of AE, and III.16's second
part puts a point of AF within the circle. -/
theorem Prop16.semicircle_gt {A B D E F : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hBAE : ∠ B A E = ∟) (hAE_out : Outside A E ABC) (hAE_in : FallsWithin A E ABC)
    (hF : SameSideOf F E A B) (hBAF : ∠ B A F < ∟) :
    (MixedAngle.ofSegment A B ABC E).Exceeds B F := by
  have hlt : ∠ B A F < ∠ B A E := by rw [hBAE]; exact hBAF
  have hFB : SameSideOf F B A E := sameSideOf_of_angle_lt hF hlt
  refine Classical.byContradiction fun hnot => ?_
  have hinterposed : ∀ G : Point, Collinear A F G → ¬ InsideCircle G ABC := fun G hG hGα =>
    hnot (semicircle_gt_of_inside hD hA hADB hE hBAE hAE_out hF hBAF hG hGα)
  obtain ⟨G, hG, hGα⟩ := hAE_in F hFB.triangle
  exact hinterposed G hG hGα

/-- **A straight line not interposed makes the remaining angle fall short of EAF.** For F on
the circle's side of AE with the angle EAF acute, and a point G of the straight line AF
within the circle: the remaining angle comes as near A as we please
(`Prop16.horn_nearVertex`); near A it lies within the angle EAF (`Prop16.horn_within_of`);
and every circle about A holds whole circles within the angle EAF and within the circle,
which are not in the horn. As for the angle of the semicircle, this is Euclid's step turned
about: an acute angle EAF that the remaining angle did not fall short of would have its
straight line AF interposed between AE and the circumference. -/
theorem Prop16.horn_lt_of_inside {A B D E F G : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hBAE : ∠ B A E = ∟) (hAE_out : Outside A E ABC) (hF : SameSideOf F B A E)
    (hEAF : ∠ E A F < ∟) (hG : Collinear A F G) (hGα : InsideCircle G ABC) :
    (MixedAngle.ofContact A E ABC B).FallsShort E F := by
  refine ⟨hF.triangle.bac, horn_nearVertex hD hA hADB hE hAE_out, ?_⟩
  show LocallyLess A (MixedAngle.ofContact A E ABC B).region (WithinAngle E A F)
  have hABE : Triangle A B E := hE
  have hlt : ∠ E A F < ∠ E A B := by
    rw [angle_symm hABE.ne₁₃.symm hABE.ne₁₂.symm, hBAE]; exact hEAF
  have hFw : WithinAngle E A B F := ⟨hF, sameSideOf_of_angle_lt hF hlt⟩
  refine ⟨horn_within_of hD hA hADB hE hAE_out hFw hG hGα, ?_⟩
  obtain ⟨γ₀, hγ₀, hnear⟩ := near_inside_of hD hA hADB hE hAE_out hFw hG hGα
  exact (near_across hFw.1.triangle.cab ⟨γ₀, hγ₀, fun P hP hPF => hnear P hP (Or.inr hPF)⟩
    (outside_of_onRay hAE_out)).1.mono fun P hP =>
      ⟨WithinAngle.comm.1 hP.1, fun h' => (MixedAngle.region_of_contact.1 h').2.1 hP.2⟩

/-- **The remaining angle falls short of the acute angle EAF**, by Euclid's reductio. For F
on the circle's side of AE with the angle EAF acute, suppose the remaining angle does not
fall short of the angle EAF. Then the straight line AF is interposed between AE and the
circumference: no point of it is within the circle, for a point within would make the
remaining angle fall short of EAF (`Prop16.horn_lt_of_inside`). But such a straight line
cannot be interposed: AF is not AE, and III.16's second part puts a point of AF within the
circle. -/
theorem Prop16.horn_lt {A B D E F : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hBAE : ∠ B A E = ∟) (hAE_out : Outside A E ABC) (hAE_in : FallsWithin A E ABC)
    (hF : SameSideOf F B A E) (hEAF : ∠ E A F < ∟) :
    (MixedAngle.ofContact A E ABC B).FallsShort E F := by
  refine Classical.byContradiction fun hnot => ?_
  have hinterposed : ∀ G : Point, Collinear A F G → ¬ InsideCircle G ABC := fun G hG hGα =>
    hnot (horn_lt_of_inside hD hA hADB hE hBAE hAE_out hF hEAF hG hGα)
  obtain ⟨G, hG, hGα⟩ := hAE_in F hF.triangle
  exact hinterposed G hG hGα


/-- **The angle of the semicircle as Euclid draws it.** A is on the circle, the ray AB passes
within it at the centre D, and E is off AB. -/
theorem Prop16.semicircle_wellFormed {A B D E : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E) :
    (MixedAngle.ofSegment A B ABC E).WellFormed :=
  ⟨hA, ⟨D, OnRay.of_between hADB, centre_inside hD⟩, hE⟩

/-- **The angle of contact as Euclid draws it.** A is on the circle; AE, at right angles to
the diameter, touches it, by the porism; the ray AB passes within it at the centre D; and B
is off AE. -/
theorem Prop16.horn_wellFormed {A B D E : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hBAE : ∠ B A E = ∟) : (MixedAngle.ofContact A E ABC B).WellFormed := by
  have hABE : Triangle A B E := hE
  have hDray : OnRay D A B := OnRay.of_between hADB
  have hDAE : ∠ D A E = ∟ := by
    rw [angle_onRay_left hDray hABE.ne₁₃.symm]; exact hBAE
  have hDAE' : Triangle D A E := by
    obtain ⟨L, hA_L, hB_L⟩ := Postulate1 A B hABE.ne₁₂
    have hD_L : OnLine D L := on_line_of_between_ends hADB hA_L hB_L
    exact (Triangle.of_line hA_L hD_L (ne_of_between hADB) (hABE.off_line hA_L hB_L)).bac
  exact ⟨hA, Prop16.porism hD hA hDAE' hDAE, ⟨D, hDray, centre_inside hD⟩, hABE.acb⟩

/-- **III.16: the angle of the semicircle is greater than any acute rectilineal angle.** In
Euclid's figure, the circle ABC about D with AB along the diameter and AE at right angles to it,
the angle of the semicircle, contained by the straight line BA and the circumference on E's
side, is a mixed angle as Euclid draws it, and it exceeds every acute angle BAF placed at A
along AB on that side: by Euclid's reductio from the second part of III.16, that otherwise
AF would be interposed between AE and the circumference (`Prop16.semicircle_gt`). Every
acute rectilineal angle can be placed so (`Prop16.acute`). -/
theorem Prop16.semicircle {A B D E : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hBAE : ∠ B A E = ∟) :
    (MixedAngle.ofSegment A B ABC E).WellFormed ∧
      ∀ F : Point, SameSideOf F E A B → ∠ B A F < ∟ →
        (MixedAngle.ofSegment A B ABC E).Exceeds B F := by
  have h := Prop16 hD hA hADB hE hBAE
  exact ⟨semicircle_wellFormed hD hA hADB hE,
    fun F hF hBAF => semicircle_gt hD hA hADB hE hBAE h.1 h.2 hF hBAF⟩

/-- **III.16: the remaining angle is less than any acute rectilineal angle.** In Euclid's
figure, the remaining angle, contained by the circumference and the straight line AE, is a
mixed angle as Euclid draws it, and it falls short of every acute angle EAF placed at A
along AE on the circle's side: by Euclid's reductio from the second part of III.16, that
otherwise AF would be interposed between AE and the circumference (`Prop16.horn_lt`). Every
acute rectilineal angle can be placed so (`Prop16.acute`). -/
theorem Prop16.remaining {A B D E : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hBAE : ∠ B A E = ∟) :
    (MixedAngle.ofContact A E ABC B).WellFormed ∧
      ∀ F : Point, SameSideOf F B A E → ∠ E A F < ∟ →
        (MixedAngle.ofContact A E ABC B).FallsShort E F := by
  have h := Prop16 hD hA hADB hE hBAE
  exact ⟨horn_wellFormed hD hA hADB hE hBAE,
    fun F hF hEAF => horn_lt hD hA hADB hE hBAE h.1 h.2 hF hEAF⟩

/-- **III.16, for any acute rectilineal angle.** Every acute rectilineal angle XYZ can be
placed at A [I. 23]: along AB on E's side, where the angle of the semicircle exceeds it, and
along AE on the circle's side, where the remaining angle falls short of it. -/
theorem Prop16.acute {A B D E X Y Z : Point} {ABC : Circle} (hD : Centre D ABC)
    (hA : OnCircle A ABC) (hADB : Between A D B) (hE : ¬ Collinear A B E)
    (hBAE : ∠ B A E = ∟) (hXYZ : Triangle X Y Z) (hacute : ∠ X Y Z < ∟) :
    (∃ F : Point, SameSideOf F E A B ∧ ∠ B A F = ∠ X Y Z ∧
        (MixedAngle.ofSegment A B ABC E).Exceeds B F) ∧
      ∃ F : Point, SameSideOf F B A E ∧ ∠ E A F = ∠ X Y Z ∧
        (MixedAngle.ofContact A E ABC B).FallsShort E F := by
  have hABE : Triangle A B E := hE
  have h := Prop16 hD hA hADB hE hBAE
  constructor
  · obtain ⟨F, G, hG, hF, hFAG⟩ := BookI.Prop23 hABE.ne₁₂ hXYZ hE
    have hFA : F ≠ A := hF.triangle.ne₁₃.symm
    have hBAF : ∠ B A F = ∠ X Y Z := by
      rw [angle_symm hABE.ne₁₂.symm hFA, ← angle_onRay_right hG hFA, hFAG]
    exact ⟨F, hF, hBAF, semicircle_gt hD hA hADB hE hBAE h.1 h.2 hF (hBAF ▸ hacute)⟩
  · obtain ⟨F, G, hG, hF, hFAG⟩ := BookI.Prop23 hABE.ne₁₃ hXYZ hABE.acb
    have hFA : F ≠ A := hF.triangle.ne₁₃.symm
    have hEAF : ∠ E A F = ∠ X Y Z := by
      rw [angle_symm hABE.ne₁₃.symm hFA, ← angle_onRay_right hG hFA, hFAG]
    exact ⟨F, hF, hEAF, horn_lt hD hA hADB hE hBAE h.1 h.2 hF (hEAF ▸ hacute)⟩

/-! ## III.16 at any point of a circle

Let AT be drawn from A at right angles to the radius; III.16 says that it falls without the
circle and that every other straight line through A falls within it. -/




/-- **The two parts of III.16 at any point of a circle.** A straight line AT at right angles
to the radius OA satisfies them: OA is produced beyond O to B, and the angle BAT is the
angle OAT. -/
theorem Prop16.tangent_parts {A O T : Point} {α : Circle} (hO : Centre O α)
    (hA : OnCircle A α) (hT : ¬ Collinear A O T) (hOAT : ∠ O A T = ∟) :
    Prop16.Outside A T α ∧ Prop16.FallsWithin A T α := by
  have hAOT : Triangle A O T := hT
  obtain ⟨B, hAOB⟩ := produce hAOT.ne₁₂
  have hBray : OnRay B A O := OnRay.of_beyond hAOB
  have hBAT : ∠ B A T = ∟ := by
    rw [angle_onRay_left hBray hAOT.ne₁₃.symm]; exact hOAT
  have hABT : ¬ Collinear A B T :=
    ((sameSideOf_congr_line hBray).2 (sameSideOf_self hAOT)).triangle
  exact Prop16 hO hA hAOB hABT hBAT











end Elements.BookIII
