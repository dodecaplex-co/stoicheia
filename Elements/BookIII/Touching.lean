import Elements.Figure.Basics
import Elements.BookIII.Squares
import Elements.BookI.Prop04
import Elements.BookI.Prop23
import Elements.BookI.Prop25
import Elements.BookIII.Prop02
import Elements.BookIII.MixedAngles
import Elements.BookIII.Prop10

/-!
# Book III: circles that touch one another, from the point of contact

Definition III.3 is read at the point (`Elements/Foundations/DefinitionsIII.lean`): circles
touch within at A when near A no point of the inner circle is outside the outer, and
without when near A no point is within both. Euclid's proofs of III.11 and III.12 read
more than that from their figures. Heath: III.11's proof "is beset with difficulties in
consequence of what it tacitly assumes in the figure", and III.12's "is valid provided
only that ... C is not within the circle ADE and D is not within the circle ABC" (vol. 2,
pp. 25, 28). Here those figure facts are proved from the reading at the point, before
III.11 and III.12 use them, and nothing is assumed for them:

* `Touching.internal_within`: if ADE touches ABC within at A, no point of ADE anywhere is
  outside ABC. This is the first two steps of Camerer's note as Heath reports it (p. 25):
  the circles "cannot *intersect* at any point", so that one is "*entirely* within the
  other".
* `Touching.external_apart`: if the circles touch without at A, no point of the one is
  within the other. This is Heath's proviso for III.12 (pp. 28 to 29).
* `Touching.internal_minimum`, `Touching.external_minimum`: as near A as we please, the
  inner circle has points within the outer, and a circle touching without has points
  outside the other. Heath says these "must indeed be admitted" and "constitute a minimum
  admission necessary to the proof of III. 6" (p. 3); here they are proved, by III.10, and
  III.6 does not use them.

**The route.** It is Heath's shortening of Camerer (p. 26). Heath takes the point D where
FG produced beyond G meets the inner circle, and H where it meets the outer: if GD is
greater than GH, "then the 'inner' circle must cut the 'outer' circle at some point
between A and D, say X"; a common point X on one side of the line of centres has "another
corresponding point on the other side"; and "the two circles will have at least three
points common: which is impossible" [III. 10]. Here the same is proved of any point D of
the inner circle outside the outer. Heath gives no proof that X exists, or that it is not
A. Both are supplied. X exists by the step Euclid takes for granted in I.1, that circles
each passing through a point within the other cut one another (System E, Intersection 5),
from which a circle with one point within another circle and one outside it is shown to
cut it (`circles_meet_of_on_inside_outside`), on a chosen side of the line of centres
(Intersections 8 and 9). That X is not A is proved by I.25 at the centre G of the inner
circle: a point P of the inner circle is taken near A, with the angle FGP greater than
FGA, and X, being farther from F than P while GX is equal to GP, has the angle FGX greater
still (`Touching.crossing_far`; `Touching.crossing_near` for contact without). That step
is ours, not Heath's. The corresponding point Y is made as III.7 makes its second straight
line, by copying the angle at G [I. 23, I. 4] (`Touching.reflected_common`).

**What does the work.** When A is off the straight line through the centres, which is
Euclid's own figure in III.11 and III.12, the comparison by I.25 near the point of contact
carries the weight: the same comparison, made of P against A instead of X against P, would
by itself show that the circles cross at A, with no point D and no three common points.
The three common points do work of their own only when A is on the line of centres. So
Heath's repair, made rigorous without a postulate about arcs, costs as much as a direct
proof would; it is kept because it lets Euclid's own sentences stand in III.11 and III.12.
-/

namespace Elements.BookIII

open Tacit

/-! ### The words, turned about and compared -/

/-- Circles that cut one another at C, in the other order. -/
theorem _root_.Elements.CirclesCutAt.symm {α β : Circle} {C : Point}
    (h : CirclesCutAt α β C) : CirclesCutAt β α C :=
  ⟨h.2.1, h.1, fun hs => h.2.2.1 hs.symm, h.2.2.2.2, h.2.2.2.1⟩

/-- Circles that touch one another at C, in the other order. -/
theorem _root_.Elements.CirclesTouchAt.symm {α β : Circle} {C : Point}
    (h : CirclesTouchAt α β C) : CirclesTouchAt β α C :=
  ⟨h.2.1, h.1, fun hs => h.2.2.1 hs.symm, fun hc => h.2.2.2 hc.symm⟩

/-- Circles that touch without at C, in the other order. -/
theorem _root_.Elements.TouchesExternallyAt.symm {α β : Circle} {C : Point}
    (h : TouchesExternallyAt α β C) : TouchesExternallyAt β α C := by
  obtain ⟨hCα, hCβ, hd, γ, hγ, hn⟩ := h
  exact ⟨hCβ, hCα, fun hs => hd hs.symm, γ, hγ, fun P hP hPβ hPα => hn P hP hPα hPβ⟩

/-- **Circles that touch within at C touch at C** (Definition III.3): they do not cut one
another there, for where circles cut, the inner would have points outside the outer as
near C as we please. -/
theorem _root_.Elements.TouchesInternallyAt.touch {α β : Circle} {C : Point}
    (h : TouchesInternallyAt α β C) : CirclesTouchAt α β C := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun hc => ?_⟩
  obtain ⟨γ, hγ, hn⟩ := h.2.2.2
  obtain ⟨Q, hQγ, hQβ, hQout⟩ := (hc.2.2.2.2 γ hγ).2
  exact hn Q hQγ hQβ hQout

/-- **Circles that touch without at C touch at C** (Definition III.3): they do not cut one
another there. Where circles cut, a point P of `β` within `α` lies as near C as we please,
and a point of the straight line CP is then within both [III. 2]. -/
theorem _root_.Elements.TouchesExternallyAt.touch {α β : Circle} {C : Point}
    (h : TouchesExternallyAt α β C) : CirclesTouchAt α β C := by
  refine ⟨h.1, h.2.1, h.2.2.1, fun hc => ?_⟩
  obtain ⟨γ, hγ, hn⟩ := h.2.2.2
  obtain ⟨P, hPγ, hPβ, hPα⟩ := (hc.2.2.2.2 γ hγ).1
  have hCP : C ≠ P := fun e => inside_not_on hPα (e ▸ h.1)
  obtain ⟨L, hCL, hPL⟩ := Postulate1 C P hCP
  obtain ⟨Q, _, hCQP, _⟩ := exists_point_between hCL hPL hCP []
  exact hn Q (Prop2.within (Or.inl (centre_inside hγ)) (Or.inl hPγ) hCQP)
    (Prop2.within (Or.inr h.1) (Or.inl hPα) hCQP) (Prop2 h.2.1 hPβ Q hCQP)

/-- **Circles that cut one another at C meet at two points, and each passes within the
other**: Euclid's "cut one another at the points B, C" in III.5. Each has a point within
the other where they cross at C, and circles so placed meet at two points (System E,
Intersection 5). -/
theorem _root_.Elements.CirclesCutAt.whole {α β : Circle} {C : Point}
    (h : CirclesCutAt α β C) :
    CirclesMeet α β ∧ (∃ P : Point, OnCircle P α ∧ InsideCircle P β) ∧
      ∃ P : Point, OnCircle P β ∧ InsideCircle P α := by
  obtain ⟨γ, hγ⟩ := exists_circle_about C
  obtain ⟨P, _, hPα, hPβ⟩ := (h.2.2.2.1 γ hγ).1
  obtain ⟨Q, _, hQβ, hQα⟩ := (h.2.2.2.2 γ hγ).1
  exact ⟨circles_meet hPα hQα hPβ hQβ, ⟨P, hPα, hPβ⟩, ⟨Q, hQβ, hQα⟩⟩

/-! ### Near the point of contact -/

/-- A point outside a circle is farther from the centre than the circumference: were it
nearer, it would be within; at the same distance, on it (System E, Diagram-segment 3
and 4). -/
theorem Touching.len_lt_of_outside {F C P : Point} {α : Circle} (hF : Centre F α)
    (hC : OnCircle C α) (hP : OutsideCircle P α) : ‖F C‖ < ‖F P‖ := by
  rcases lt_trichotomy ‖F P‖ ‖F C‖ with h | h | h
  · exact absurd (inside_of_len_lt hF hC h) hP.1
  · exact absurd (on_circle_of_len_eq hF hC h) hP.2
  · exact h

/-- **Near a point off a straight line, every point is on its side.** If C is off the
straight line GF, there is a point N other than C such that every point nearer C than N is
on C's side of GF. This is `surrounds_sameSideOf` (`Elements/BookIII/MixedAngles.lean`),
said with a distance in place of a circle, and it is cited from there: C is on its own side
of GF (System E, Same side 1), so every point within the circle about C through the foot of
the perpendicular from C to GF is on that side; N is a point of that circle (System E,
Points 7), and a point nearer C than N is within it (System E, Diagram-segment 4). -/
theorem Touching.sameSide_of_near {C F G : Point} (hGFC : Triangle G F C) :
    ∃ N : Point, N ≠ C ∧ ∀ X : Point, ‖C X‖ < ‖C N‖ → SameSideOf X C G F := by
  have hCC : SameSideOf C C G F := by
    obtain ⟨L, hG_L, hF_L⟩ := Postulate1 G F hGFC.ne₁₂
    exact SameSideOf.of_line hGFC.ne₁₂ hG_L hF_L (same_side_refl (hGFC.off_line hG_L hF_L))
  obtain ⟨δ, hδ, hall⟩ := surrounds_sameSideOf hCC
  obtain ⟨N, hN, -⟩ := exists_point_on_circle δ []
  exact ⟨N, ne_of_centre_of_on hδ hN, fun X hX => hall X (inside_of_len_lt hδ hN hX)⟩

/-- **A small circle about the point of contact.** Within any circle `γ` about a point C of
the circle `β`, with G its centre, which every circle has (`Tacit.exists_centre`), a circle
`δ` about C can be drawn that cuts `β`, and whose
points are all within `γ` and nearer C than a given point N. Its radius is CA, for a point A
of CG taken near C (`exists_between_nearer`, twice). A is within `β`, being between its
centre and C, and C, the centre of `δ`, is within `δ` and on `β`; so the circles cut
(System E, Intersection 5). -/
theorem Touching.small {β γ : Circle} {C N : Point} (hC : OnCircle C β)
    (hγ : Centre C γ) (hCN : C ≠ N) :
    ∃ δ : Circle, Centre C δ ∧ CirclesMeet δ β ∧
      ∀ X : Point, OnCircle X δ → InsideCircle X γ ∧ ‖C X‖ < ‖C N‖ := by
  obtain ⟨G, hG⟩ := exists_centre β
  obtain ⟨K, hK, -⟩ := exists_point_on_circle γ []
  have hCK : C ≠ K := (ne_of_centre_of_on hγ hK).symm
  have hCG : C ≠ G := ne_of_centre_of_on hG hC
  obtain ⟨A₁, hCA₁G, hA₁⟩ := exists_between_nearer (O := C) (P := C) (Q := G) (C := K) hCG
    (Or.inl rfl) (by rw [len_self]; exact len_pos hCK)
  obtain ⟨A, hCAA₁, hA⟩ := exists_between_nearer (O := C) (P := C) (Q := A₁) (C := N)
    (ne_of_between hCA₁G) (Or.inl rfl) (by rw [len_self]; exact len_pos hCN)
  have hCAG : Between C A G := between_of_between_left hCA₁G hCAA₁
  obtain ⟨δ, hδ, hAδ⟩ := Postulate3 C A (ne_of_between hCAG)
  have hAβ : InsideCircle A β := InsideCircle.of_between_centre hG hC (between_symm hCAG)
  refine ⟨δ, hδ, circles_meet hAδ (centre_inside hδ) hAβ hC, fun X hX => ?_⟩
  have hCX : ‖C X‖ = ‖C A‖ := Definition15 hδ hX hAδ
  refine ⟨inside_of_len_lt hγ hK ?_, ?_⟩
  · rw [hCX]; exact lt_trans (len_lt_of_between hCAA₁) hA₁
  · rw [hCX]; exact hA

/-- **Points of a circle near A, on either side of the radius GA.** Let A be a point of the
circle `β` with centre G, off the straight line GF, and `γ` any circle about A. Then `β`
has a point P within `γ`, on A's side of GF, with the angle FGP less than FGA, and a point
Q within `γ`, on A's side of GF, with the angle FGQ greater than FGA: a small circle about
A cuts `β` on each side of GA (`Touching.small`; System E, Intersections 8 and 9), and the
angles at G add. Nothing is said of contact, and no distance from F is compared. -/
theorem Touching.near_arc_points {β γ : Circle} {A F G : Point}
    (hG : Centre G β) (hA : OnCircle A β) (hGFA : Triangle G F A)
    (hγ : Centre A γ) :
    (∃ P, OnCircle P β ∧ InsideCircle P γ ∧ SameSideOf P A G F ∧
      ∠ F G P < ∠ F G A) ∧
    (∃ Q, OnCircle Q β ∧ InsideCircle Q γ ∧ SameSideOf Q A G F ∧
      ∠ F G A < ∠ F G Q) := by
  obtain ⟨N, hNA, hside⟩ := Touching.sameSide_of_near hGFA
  obtain ⟨δ, hδ, hm, hsmall⟩ := Touching.small hA hγ hNA.symm
  obtain ⟨L, hGL, hFL⟩ := Postulate1 G F hGFA.ne₁₂
  obtain ⟨M, hAM, hGM⟩ := Postulate1 A G hGFA.ne₁₃.symm
  have hFM : ¬ OnLine F M := hGFA.acb.off_line hGM hAM
  constructor
  · obtain ⟨P, hPδ, hP, hPF⟩ := circles_meet_same_side hm hδ hG hAM hGM hFM
    have hPA := hside P (hsmall P hPδ).2
    have hPF' := SameSideOf.of_line hGFA.ne₁₃ hGM hAM hPF
    refine ⟨P, hP, (hsmall P hPδ).1, hPA, ?_⟩
    rw [angle_add_of_within hPA hPF']
    exact CommonNotion5 hPF'.triangle.cab.angle_pos
  · obtain ⟨Q, hQδ, hQ, hQF⟩ := circles_meet_opposite_side hm hδ hG hAM hGM hFM
    have hQA := hside Q (hsmall Q hQδ).2
    have hGQ : G ≠ Q := fun e => hQF.1 (e ▸ hGM)
    obtain ⟨K, hGK, hQK⟩ := Postulate1 G Q hGQ
    have hFAK : SameSide F A K :=
      triple_incidence2 hGL hGM hGK hFL hAM hQK (hQA.symm.sameSide hGL hFL)
        (fun hs => hQF.2.2 (same_side_symm hs)) hQF.1 hGFA.ne₁₂.symm
    refine ⟨Q, hQ, (hsmall Q hQδ).1, hQA, ?_⟩
    rw [angle_add_of_within hQA.symm
      (SameSideOf.of_line hGQ hGK hQK (same_side_symm hFAK))]
    exact CommonNotion5 (Triangle.of_line hAM hGM hGFA.ne₁₃.symm hQF.1).angle_pos

/-! ### Heath's "minimum admission", proved -/

/-- **A circle touching another within has points within it as near the point of contact as
we please**: within every circle `γ` about C. Heath says this "must indeed be admitted"
(vol. 2, p. 3). A small circle about C cuts `β` at two points near C (`Touching.small`).
If neither were within `α`, both would be on `α`, since near C no point of `β` is outside
`α`; with C the circles would have three common points, and coincide [III. 10]. -/
theorem Touching.internal_minimum {α β γ : Circle} {C : Point}
    (h : TouchesInternallyAt α β C) (hγ : Centre C γ) :
    ∃ P : Point, InsideCircle P γ ∧ OnCircle P β ∧ InsideCircle P α := by
  obtain ⟨ε, hε, hn⟩ := h.2.2.2
  obtain ⟨N, hN, _⟩ := exists_point_on_circle γ []
  obtain ⟨δ, hδ, ⟨B, D, hBD, hBδ, hBβ, hDδ, hDβ⟩, hsmall⟩ :=
    Touching.small h.2.1 hε (ne_of_centre_of_on hγ hN).symm
  have nearγ : ∀ X : Point, OnCircle X δ → InsideCircle X γ :=
    fun X hX => inside_of_len_lt hγ hN (hsmall X hX).2
  by_cases hBα : InsideCircle B α
  · exact ⟨B, nearγ B hBδ, hBβ, hBα⟩
  by_cases hDα : InsideCircle D α
  · exact ⟨D, nearγ D hDδ, hDβ, hDα⟩
  have onα : ∀ X : Point, OnCircle X δ → OnCircle X β →
      ¬ InsideCircle X α → OnCircle X α := by
    intro X hXδ hXβ hnot
    exact Classical.byContradiction fun hnoton =>
      hn X (hsmall X hXδ).1 hXβ ⟨hnot, hnoton⟩
  exact False.elim (h.2.2.1 (Prop10 h.1 h.2.1
    (onα B hBδ hBβ hBα) hBβ (onα D hDδ hDβ hDα) hDβ
    (ne_of_centre_of_on hδ hBδ).symm (ne_of_centre_of_on hδ hDδ).symm hBD))

/-- Near a point C of contact without, no point P of `β` is within `α`: a point of the
straight line CP near C would be within both circles [III. 2]. -/
theorem Touching.external_not_inside {α β γ : Circle} {C P : Point}
    (hCα : OnCircle C α) (hCβ : OnCircle C β) (hγ : Centre C γ)
    (hn : ∀ Q, InsideCircle Q γ → InsideCircle Q α → ¬ InsideCircle Q β)
    (hPγ : InsideCircle P γ) (hPβ : OnCircle P β) : ¬ InsideCircle P α := by
  intro hPα
  have hCP : C ≠ P := fun e => inside_not_on hPα (e ▸ hCα)
  obtain ⟨L, hCL, hPL⟩ := Postulate1 C P hCP
  obtain ⟨Q, _, hCQP, _⟩ := exists_point_between hCL hPL hCP []
  exact hn Q (Prop2.within (Or.inl (centre_inside hγ)) (Or.inl hPγ) hCQP)
    (Prop2.within (Or.inr hCα) (Or.inl hPα) hCQP) (Prop2 hCβ hPβ Q hCQP)

/-- **A circle touching another without has points outside it as near the point of contact
as we please**: within every circle `γ` about C. Heath says this too "must indeed be
admitted" (vol. 2, p. 3). A small circle about C cuts `β` at two points near C; neither is
within `α` (`Touching.external_not_inside`), and were both on `α`, the circles would have
three common points [III. 10]. -/
theorem Touching.external_minimum {α β γ : Circle} {C : Point}
    (h : TouchesExternallyAt α β C) (hγ : Centre C γ) :
    ∃ P : Point, InsideCircle P γ ∧ OnCircle P β ∧ OutsideCircle P α := by
  obtain ⟨ε, hε, hn⟩ := h.2.2.2
  obtain ⟨N, hN, _⟩ := exists_point_on_circle γ []
  obtain ⟨δ, hδ, ⟨B, D, hBD, hBδ, hBβ, hDδ, hDβ⟩, hsmall⟩ :=
    Touching.small h.2.1 hε (ne_of_centre_of_on hγ hN).symm
  have nearγ : ∀ X : Point, OnCircle X δ → InsideCircle X γ :=
    fun X hX => inside_of_len_lt hγ hN (hsmall X hX).2
  have notin : ∀ X : Point, OnCircle X δ → OnCircle X β → ¬ InsideCircle X α :=
    fun X hXδ hXβ => Touching.external_not_inside h.1 h.2.1 hε hn (hsmall X hXδ).1 hXβ
  by_cases hBα : OnCircle B α
  · by_cases hDα : OnCircle D α
    · exact False.elim (h.2.2.1 (Prop10 h.1 h.2.1 hBα hBβ hDα hDβ
        (ne_of_centre_of_on hδ hBδ).symm (ne_of_centre_of_on hδ hDδ).symm hBD))
    · exact ⟨D, nearγ D hDδ, hDβ, notin D hDδ hDβ, hDα⟩
  · exact ⟨B, nearγ B hBδ, hBβ, notin B hBδ hBβ, hBα⟩

/-! ### Three common points -/

/-- **Where the inner circle would cut the outer, towards D.** Let F be the centre of `α`
and G of `β`; let P be a point of `β` within `α`, off the straight line GF, and D a point
of `β` outside `α`. Then the circles have a common point X on P's side of GF
(`circles_meet_of_on_inside_outside`; System E, Intersections 8), and the angle FGX is
greater than FGP: GF is common, GX is equal
to GP, and FX, a radius of `α`, is greater than FP [I. 25]. So X lies beyond P as seen
from G. This is the placement of Heath's point X "between A and D" (vol. 2, p. 26), which
he does not prove; the proof by I.25 is ours. -/
theorem Touching.crossing_far {α β : Circle} {F G P D : Point}
    (hF : Centre F α) (hG : Centre G β) (hP : OnCircle P β)
    (hPin : InsideCircle P α) (hD : OnCircle D β) (hDout : OutsideCircle D α)
    (hGFP : Triangle G F P) :
    ∃ X, OnCircle X α ∧ OnCircle X β ∧ SameSideOf X P G F ∧
      ∠ F G P < ∠ F G X := by
  have hm := circles_meet_of_on_inside_outside hP (Or.inr hD) hPin hDout
  obtain ⟨L, hGL, hFL⟩ := Postulate1 G F hGFP.ne₁₂
  obtain ⟨X, hXβ, hXα, hXP⟩ :=
    circles_meet_same_side hm hG hF hGL hFL (hGFP.off_line hGL hFL)
  have hs := SameSideOf.of_line hGFP.ne₁₂ hGL hFL hXP
  exact ⟨X, hXα, hXβ, hs, BookI.Prop25 hs.triangle hGFP rfl
    (Definition15 hG hXβ hP) (len_lt_of_inside hF hXα hPin)⟩

/-- **Where a circle touching without would cut the other, towards D.** As
`Touching.crossing_far`, with P outside `α` and D within it: the common point X on P's
side of GF has the angle FGX less than FGP, FX being less than FP [I. 25]. This is the
placement of the points where, in Heath's words, "the circles must have cut between A and
C and between A and D" (vol. 2, p. 29). -/
theorem Touching.crossing_near {α β : Circle} {F G P D : Point}
    (hF : Centre F α) (hG : Centre G β) (hP : OnCircle P β)
    (hPout : OutsideCircle P α) (hD : OnCircle D β) (hDin : InsideCircle D α)
    (hGFP : Triangle G F P) :
    ∃ X, OnCircle X α ∧ OnCircle X β ∧ SameSideOf X P G F ∧
      ∠ F G X < ∠ F G P := by
  have hm := circles_meet_of_on_inside_outside hD (Or.inr hP) hDin hPout
  obtain ⟨L, hGL, hFL⟩ := Postulate1 G F hGFP.ne₁₂
  obtain ⟨X, hXβ, hXα, hXP⟩ :=
    circles_meet_same_side hm hG hF hGL hFL (hGFP.off_line hGL hFL)
  have hs := SameSideOf.of_line hGFP.ne₁₂ hGL hFL hXP
  exact ⟨X, hXα, hXβ, hs, BookI.Prop25 hGFP hs.triangle rfl
    (Definition15 hG hP hXβ) (Touching.len_lt_of_outside hF hXα hPout)⟩

/-- **The corresponding point on the other side of the line of centres.** "If two circles
have a common point X lying on one side of the line of centres, they must have another
corresponding point on the other side of the line of centres" (Heath, vol. 2, p. 26). On
the other side of GF the angle FGX is copied at G [I. 23], and its arm meets `β` at Y;
then GF is common, GY is equal to GX, and the angles at G are equal, so FY is equal to FX
[I. 4], and Y is on `α` too. Heath, citing III.7 and III.8, draws equal angles at both
centres; one angle at G and I.4 are enough. -/
theorem Touching.reflected_common {α β : Circle} {F G X : Point}
    (hF : Centre F α) (hG : Centre G β) (hXα : OnCircle X α)
    (hXβ : OnCircle X β) (hGFX : Triangle G F X) :
    ∃ Y, OnCircle Y α ∧ OnCircle Y β ∧ OppositeSidesOf Y X G F := by
  obtain ⟨L, hGL, hFL⟩ := Postulate1 G F hGFX.ne₁₂
  obtain ⟨P, hPX, _⟩ := exists_point_opposite_side (hGFX.off_line hGL hFL) []
  obtain ⟨Y', F', hF', hY', hang⟩ := BookI.Prop23 hGFX.ne₁₂ hGFX.cab
    (Triangle.of_line hGL hFL hGFX.ne₁₂ hPX.1)
  have hGY' : G ≠ Y' := hY'.triangle.ne₁₃
  obtain ⟨N, hGN, hY'N⟩ := Postulate1 G Y' hGY'
  obtain ⟨Q, hY'GQ⟩ := produce hGY'.symm
  have hQN := on_line_of_between hY'GQ hY'N hGN
  obtain ⟨Y, hYβ, _, hYGQ⟩ := line_circle_beyond (centre_inside hG) hGN hQN
    (ne_of_between (between_symm hY'GQ))
  have hYray := OnRay.of_between_between (between_symm hY'GQ) (between_symm hYGQ)
  have hYP := SameSideOf.of_onRay hYray hY'
  have hYX := hYP.trans_opposite (OppositeSidesOf.of_line hGFX.ne₁₂ hGL hFL hPX)
  have hFGY : ∠ F G Y = ∠ X G F :=
    (angle_eq_of_onRay hF'.symm hYray).trans
      ((angle_symm hF'.2.1 hGY'.symm).trans hang)
  have hGYF : Triangle G Y F := hYX.triangle.acb
  have heq : ∠ X G F = ∠ Y G F := by
    rw [← hFGY, angle_symm hGFX.ne₁₂.symm hGYF.ne₁₂.symm]
  have hXY : ‖X F‖ = ‖Y F‖ := (BookI.Prop4 hGFX.acb hGYF
    (Definition15 hG hXβ hYβ) rfl heq).1
  have hFY : ‖F Y‖ = ‖F X‖ := by
    rw [len_symm F Y, len_symm F X]
    exact hXY.symm
  exact ⟨Y, on_circle_of_len_eq hF hXα hFY, hYβ, hYX⟩

/-- **Three common points.** If, besides A, the circles have a common point X other than A
on A's side of the line of centres, they coincide: X has its corresponding point Y on the
other side (`Touching.reflected_common`), and A, X, Y are three common points [III. 10].
"Hence the two circles will have at least three points common: which is impossible"
(Heath, vol. 2, p. 26). -/
theorem Touching.three_points {α β : Circle} {A X F G : Point}
    (hF : Centre F α) (hG : Centre G β) (hAα : OnCircle A α) (hAβ : OnCircle A β)
    (hXα : OnCircle X α) (hXβ : OnCircle X β) (hAX : A ≠ X)
    (hXA : SameSideOf X A G F) : SameCircle α β := by
  obtain ⟨Y, hYα, hYβ, hYX⟩ := Touching.reflected_common hF hG hXα hXβ hXA.triangle
  obtain ⟨L, hGL, hFL⟩ := Postulate1 G F hXA.1
  have hos := hYX.oppositeSides hGL hFL
  have hAY : A ≠ Y := by
    intro e
    subst Y
    exact hos.2.2 (hXA.symm.sameSide hGL hFL)
  have hXY : X ≠ Y := by
    intro e
    subst Y
    exact hos.2.2 (same_side_refl hos.1)
  exact Prop10 hAα hAβ hXα hXβ hYα hYβ hAX hAY hXY

/-- **Three common points, when A is on the line of centres.** If the circles meet at A on
the straight line through their centres, and meet besides at two points, they coincide:
one of those points, X, is off the line of centres (System E, Intersection 8), its
corresponding point Y is on the other side, and A, X, Y are three common points
[III. 10]. -/
theorem Touching.meeting_axis {α β : Circle} {A F G : Point} {L : Line}
    (hF : Centre F α) (hG : Centre G β) (hFG : F ≠ G)
    (hFL : OnLine F L) (hGL : OnLine G L) (hAL : OnLine A L)
    (hAα : OnCircle A α) (hAβ : OnCircle A β)
    (hm : CirclesMeet β α) : SameCircle α β := by
  obtain ⟨B, hB, _⟩ := exists_off_line hFG []
  obtain ⟨X, hXβ, hXα, hXB⟩ := circles_meet_same_side hm hG hF hGL hFL
    (hB.off_line hFL hGL)
  have hXL := not_on_line_of_same_side hXB
  obtain ⟨Y, hYα, hYβ, hYX⟩ := Touching.reflected_common hF hG hXα hXβ
    (Triangle.of_line hGL hFL hFG.symm hXL)
  have hos := hYX.oppositeSides hGL hFL
  have hAX : A ≠ X := fun e => hXL (e ▸ hAL)
  have hAY : A ≠ Y := fun e => hos.1 (e ▸ hAL)
  have hXY : X ≠ Y := by
    intro e
    subst Y
    exact hos.2.2 (same_side_refl hos.1)
  exact Prop10 hAα hAβ hXα hXβ hYα hYβ hAX hAY hXY

/-! ### The whole circles, before III.11 and III.12 -/

/-- **The inner circle is nowhere outside the outer.** If `β` touches `α` within at A, no
point of `β` is outside `α`: Camerer's steps 1 and 2 (Heath, vol. 2, p. 25), by Heath's
shorter argument (p. 26). F and G are the centres, which are two points [III. 6].

Suppose a point D of `β` outside `α`. If A is off the straight line FG, take a point P of
`β` near A with the angle FGP greater than FGA (`Touching.near_arc_points`). If P is on
`α`, it is a second common point on A's side of FG. If not, it is within `α`, for near A
no point of `β` is outside `α`; and then the circles have a common point X with the angle
FGX greater still (`Touching.crossing_far`), which is therefore not A. Either way there
are three common points (`Touching.three_points`). If A is on FG, `β` has a point within
`α` (`Touching.internal_minimum`) and the point D outside it, so the circles cut
(`circles_meet_of_on_inside_outside`), and again there are three common points
(`Touching.meeting_axis`). But the circles are two [III. 10]. -/
theorem Touching.internal_within {α β : Circle} {A F G : Point}
    (hF : Centre F α) (hG : Centre G β) (h : TouchesInternallyAt α β A) :
    ∀ D, OnCircle D β → ¬ OutsideCircle D α := by
  have hFG : F ≠ G := fun e => Prop6 h.touch ⟨hF, e ▸ hG⟩
  obtain ⟨γ, hγ, hn⟩ := h.2.2.2
  obtain ⟨L, hFL, hGL⟩ := Postulate1 F G hFG
  intro D hD hDout
  by_cases hAL : OnLine A L
  · obtain ⟨P, _, hP, hPin⟩ := Touching.internal_minimum h hγ
    have hm := circles_meet_of_on_inside_outside hP (Or.inr hD) hPin hDout
    exact h.2.2.1 (Touching.meeting_axis hF hG hFG hFL hGL hAL h.1 h.2.1 hm)
  · have ht := Triangle.of_line hGL hFL hFG.symm hAL
    obtain ⟨P, hP, hPγ, hPA, hAPang⟩ := (Touching.near_arc_points hG h.2.1 ht hγ).2
    have hAP : A ≠ P := by
      intro e
      subst P
      exact lt_irrefl _ hAPang
    by_cases hPα : OnCircle P α
    · exact h.2.2.1 (Touching.three_points hF hG h.1 h.2.1 hPα hP hAP hPA)
    have hPin : InsideCircle P α := Classical.byContradiction fun hnot =>
      hn P hPγ hP ⟨hnot, hPα⟩
    obtain ⟨X, hXα, hXβ, hXP, hPXang⟩ :=
      Touching.crossing_far hF hG hP hPin hD hDout hPA.triangle
    have hAX : A ≠ X := by
      intro e
      subst X
      exact lt_irrefl _ (lt_trans hAPang hPXang)
    exact h.2.2.1 (Touching.three_points hF hG h.1 h.2.1 hXα hXβ hAX (hXP.trans hPA))

/-- **Of circles touching without, neither passes within the other.** If `α` and `β` touch
without at A, no point of `β` is within `α`: Heath's proviso for III.12, that "C is not
within the circle ADE and D is not within the circle ABC" (vol. 2, pp. 28 to 29), by his
three common points. F and G are the centres, which are two points [III. 6].

Suppose a point D of `β` within `α`. If A is off the straight line FG, take a point P of
`β` near A with the angle FGP less than FGA (`Touching.near_arc_points`). If P is on `α`,
it is a second common point on A's side of FG. If not, it is outside `α`
(`Touching.external_not_inside`); and then the circles have a common point X with the
angle FGX less still (`Touching.crossing_near`), which is therefore not A. Either way
there are three common points (`Touching.three_points`). If A is on FG, `β` has a point
outside `α` (`Touching.external_minimum`) and the point D within it, and again there are
three (`Touching.meeting_axis`). But the circles are two [III. 10]. -/
theorem Touching.external_apart {α β : Circle} {A F G : Point}
    (hF : Centre F α) (hG : Centre G β) (h : TouchesExternallyAt α β A) :
    ∀ D, OnCircle D β → ¬ InsideCircle D α := by
  have hFG : F ≠ G := fun e => Prop6 h.touch ⟨hF, e ▸ hG⟩
  obtain ⟨γ, hγ, hn⟩ := h.2.2.2
  obtain ⟨L, hFL, hGL⟩ := Postulate1 F G hFG
  intro D hD hDin
  by_cases hAL : OnLine A L
  · obtain ⟨P, _, hP, hPout⟩ := Touching.external_minimum h hγ
    have hm := circles_meet_of_on_inside_outside hD (Or.inr hP) hDin hPout
    exact h.2.2.1 (Touching.meeting_axis hF hG hFG hFL hGL hAL h.1 h.2.1 hm)
  · have ht := Triangle.of_line hGL hFL hFG.symm hAL
    obtain ⟨P, hP, hPγ, hPA, hPAang⟩ := (Touching.near_arc_points hG h.2.1 ht hγ).1
    have hAP : A ≠ P := by
      intro e
      subst P
      exact lt_irrefl _ hPAang
    by_cases hPα : OnCircle P α
    · exact h.2.2.1 (Touching.three_points hF hG h.1 h.2.1 hPα hP hAP hPA)
    have hPout : OutsideCircle P α :=
      ⟨Touching.external_not_inside h.1 h.2.1 hγ hn hPγ hP, hPα⟩
    obtain ⟨X, hXα, hXβ, hXP, hXPang⟩ :=
      Touching.crossing_near hF hG hP hPout hD hDin hPA.triangle
    have hAX : A ≠ X := by
      intro e
      subst X
      exact lt_irrefl _ (lt_trans hXPang hPAang)
    exact h.2.2.1 (Touching.three_points hF hG h.1 h.2.1 hXα hXβ hAX (hXP.trans hPA))

/-- **Each centre of circles touching without is outside the other circle**, as Euclid's
figure for III.12 shows it. Were the centre F of `α` on or within `β`, a point of the
straight line AF near A would be within `α`, being between its centre and A, and within
`β` [III. 2]: but near A no point is within both. -/
theorem Touching.external_centre_outside {α β : Circle} {A F : Point}
    (hF : Centre F α) (hAα : OnCircle A α) (hAβ : OnCircle A β)
    (hnear : Touching.Near A (fun P => InsideCircle P α → ¬ InsideCircle P β)) :
    OutsideCircle F β := by
  have hnot : ¬ (InsideCircle F β ∨ OnCircle F β) := by
    intro hFβ
    obtain ⟨γ, hγ, hn⟩ := hnear
    obtain ⟨K, hK, _⟩ := exists_point_on_circle γ []
    obtain ⟨P, hAPF, hPnear⟩ := exists_between_nearer (O := A) (P := A) (Q := F) (C := K)
      (ne_of_centre_of_on hF hAα) (Or.inl rfl)
      (by rw [len_self]; exact len_pos (ne_of_centre_of_on hγ hK).symm)
    exact hn P (inside_of_len_lt hγ hK hPnear)
      (InsideCircle.of_between_centre hF hAα (between_symm hAPF))
      (Prop2.within (Or.inr hAβ) hFβ hAPF)
  exact ⟨fun hi => hnot (Or.inl hi), fun ho => hnot (Or.inr ho)⟩

end Elements.BookIII
