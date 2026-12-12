import Elements.Figure.Basics
import Elements.BookIII.Squares
import Elements.BookI.Prop20
import Elements.BookI.Prop24
import Elements.BookIII.Prop02
import Elements.BookIII.Touching
import Elements.BookIII.Prop11
import Elements.BookIII.Prop12

/-!
# Book III, Proposition 13

Euclid's text, in Heath's translation: [`heath/III/13.md`](../../heath/III/13.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

The statement is Euclid's: a circle does not touch a circle at more points than one. Both
points are points of contact, said at the point (`TouchesInternallyAt`,
`TouchesExternallyAt`), and they are proved to be one point. That circles which touch have
no common point at all besides the point of contact is more than Euclid states here; Heath
says he does "practically assume" it in III.11 to III.13 (vol. 2, p. 3). It is proved after
the proposition, as the companions `Prop13.internally`, `Prop13.externally` and
`Prop13.common`.

After the proof come the figures of the whole circles, which the reading at the point does
not contain and Euclid reads off his diagrams: they are proved, and with them the reading
at the point and the whole-circle figures say the same (`Prop13.touchesInternally_iff`,
`Prop13.touchesExternally_iff`, `Prop13.circlesTouch_iff`, `Prop13.circlesCut_iff`).
-/

namespace Elements.BookIII

open Tacit

/-- A circle does not touch a circle at more points than one, whether it touch it internally or
externally. -/
theorem Prop13 {A B C D : Point} {ABDC EBFD ACK : Circle} :
    ((TouchesInternallyAt ABDC EBFD D ∨ TouchesInternallyAt EBFD ABDC D) →
      (TouchesInternallyAt ABDC EBFD B ∨ TouchesInternallyAt EBFD ABDC B) → B = D) ∧
    (TouchesExternallyAt ACK ABDC A → TouchesExternallyAt ACK ABDC C → C = A) := by
  have within : ∀ {α β : Circle}, TouchesInternallyAt α β D →
      (TouchesInternallyAt α β B ∨ TouchesInternallyAt β α B) → B = D := by
    intro α β ht htB
    -- For, if possible, let the circle ABDC touch the circle EBFD, first internally, at more
    -- points than one, namely D, B.
    refine Classical.byContradiction fun hBD => ?_
    -- Let the centre G of the circle ABDC, and the centre H of EBFD, be taken.
    obtain ⟨G, hG⟩ := exists_centre α
    obtain ⟨H, hH⟩ := exists_centre β
    -- Therefore the straight line joined from G to H will fall on B, D. [III. 11]
    /- III.11 is used at each point of contact, D and B. At B either circle may be the
       inner. -/
    have hGHD : Between G H D := Prop11 hG hH ht
    obtain ⟨L, hG_L, hH_L⟩ := Postulate1 G H (ne_of_between hGHD)
    have hD_L : OnLine D L := on_line_of_between hGHD hG_L hH_L
    have hB : OnCircle B α ∧ OnCircle B β ∧ OnLine B L := by
      rcases htB with htB | htB
      · exact ⟨htB.1, htB.2.1, on_line_of_between (Prop11 hG hH htB) hG_L hH_L⟩
      · exact ⟨htB.2.1, htB.1, on_line_of_between (Prop11 hH hG htB) hH_L hG_L⟩
    obtain ⟨hBα, hBβ, hB_L⟩ := hB
    -- Let it so fall, as BGHD.
    /- B and D are the ends of a straight line of ABDC through its centre G, so G is
       between them [III. 2]; and H is between G and D [III. 11]. -/
    have hBGD : Between B G D :=
      between_of_inside_chord hG_L hB_L hD_L (centre_inside hG) hBα ht.1 hBD
    have hBGH : Between B G H := between_cut hBGD hGHD
    -- Then, since the point G is the centre of the circle ABCD,
    -- BG is equal to GD;
    have hBG_GD : ‖B G‖ = ‖G D‖ := (len_symm B G).trans (Definition15 hG hBα ht.1)
    -- therefore BG is greater than HD;
    have hHD_BG : ‖H D‖ < ‖B G‖ := by
      rw [hBG_GD, len_symm H D, len_symm G D]
      exact len_lt_of_between (between_symm hGHD)
    -- therefore BH is much greater than HD.
    have hHD_BH : ‖H D‖ < ‖B H‖ := lt_trans hHD_BG (len_lt_of_between hBGH)
    -- Again, since the point H is the centre of the circle EBFD,
    -- BH is equal to HD;
    have hBH_HD : ‖B H‖ = ‖H D‖ := (len_symm B H).trans (Definition15 hH hBβ ht.2.1)
    -- but it was also proved much greater than it: which is impossible.
    rw [hBH_HD] at hHD_BH
    exact lt_irrefl _ hHD_BH
  -- Therefore a circle does not touch a circle internally at more points than one.
  have hinternal : (TouchesInternallyAt ABDC EBFD D ∨ TouchesInternallyAt EBFD ABDC D) →
      (TouchesInternallyAt ABDC EBFD B ∨ TouchesInternallyAt EBFD ABDC B) → B = D := by
    intro h hB
    /- The same argument serves with the circles' names exchanged. -/
    rcases h with h | h
    · exact within h hB
    · exact within h (hB.elim Or.inr Or.inl)
  -- I say further that neither does it so touch it externally.
  have hexternal : TouchesExternallyAt ACK ABDC A → TouchesExternallyAt ACK ABDC C →
      C = A := by
    intro h hC
    -- For, if possible, let the circle ACK touch the circle ABDC at more points than one, namely
    -- A, C,
    obtain ⟨hA₁, hA₂, -, γ, hγ, hnear⟩ := h
    obtain ⟨hC₁, hC₂, -⟩ := hC
    refine Classical.byContradiction fun hCA => ?_
    -- and let AC be joined.
    /- P is a point of AC near A, within the circle `γ` about A in which the contact at A
       is said. -/
    obtain ⟨K, hK, -⟩ := exists_point_on_circle γ []
    obtain ⟨P, hAPC, hPK⟩ := exists_between_nearer (O := A) (P := A) (Q := C) (C := K)
      (Ne.symm hCA) (Or.inl rfl)
      (by rw [len_self]; exact len_pos (ne_of_centre_of_on hγ hK).symm)
    -- Then, since on the circumference of each of the circles ABDC, ACK two points A, C have
    -- been taken at random, the straight line joining the points will fall within each
    -- circle; [III. 2]
    have hP₂ : InsideCircle P ABDC := Prop2 hA₂ hC₂ P hAPC
    have hP₁ : InsideCircle P ACK := Prop2 hA₁ hC₁ P hAPC
    -- but it fell within the circle ABCD and outside ACK [III. Def. 3]: which is absurd.
    /- Definition III.3 is read at A: near A no point is within both circles, and P is
       near A. Of C the argument uses only that it is on both circles. -/
    exact hnear P (inside_of_len_lt hγ hK hPK) hP₁ hP₂
  -- Therefore a circle does not touch a circle externally at more points than one.
  -- And it was proved that neither does it so touch it internally.
  -- Therefore etc.
  -- Q. E. D.
  exact ⟨hinternal, hexternal⟩

/-! ## The whole circles, proved

Euclid's Definition III.3 reads "Circles are said to touch one another which, meeting one
another, do not cut one another". Heath reports two readings of it (vol. 2, p. 3): that the
circles do not cut near the point of contact, or that they do not cut at all, and "Todhunter
thinks the latter opinion correct". Heath himself prefers to read it "as meaning simply that
the circles meet at a point but do not cut *at that point*". His reason: Euclid assumes in
III.11 to III.13, "without stating, the theorem that circles touching at one point do not
intersect anywhere else", but "he has given us, before reaching that point in the Book,
means for proving for ourselves the truth of that statement".

The edition reads the definition as Heath does (`CirclesTouchAt`, `TouchesInternallyAt`,
`TouchesExternallyAt` in `Elements/Foundations/DefinitionsIII.lean`), and here proves what
he says can be proved. The whole-circle figures are written out in full, with no words of
their own, and each is shown to hold exactly when the circles touch, or cut, at the point:

* within, the inner circle has a point within the outer (`Touching.internal_minimum`) and
  no point outside it (`Touching.internal_within`), both proved before III.11;
* without, no point is within both: the point of contact lies between the centres
  [III. 12], and then I.20 forbids it (`Touching.externally_of_between`);
* circles that touch at a point, as Definition III.3 says it, touch there within, one way
  or the other, or without (`CirclesTouchAt.cases`);
* circles that touch have no common point but the point of contact (`Prop13.common`), and
  circles that cut at a point meet at two (`CirclesCutAt.whole`).

Nothing is assumed for any of this, and no axiom is added.
-/

/-! ### From the straight line through the centres to the whole circles -/

/-- **Contact within, from the line of the centres.** If the centre G of `β` lies between the
centre F of `α` and a common point C, no point P of `β` is outside `α`: FP is not greater than
FG, GP together [I. 20], and these are FG, GC (Definition I.15), which make FC. And a point
X of `β` off the straight line FG, where a straight line through G meets `β` (System E,
Intersections 5), is within `α`: FX is less than FG, GX together [I. 20], which are FG, GC
again. -/
theorem Prop13.internally_of_between {α β : Circle} {C F G : Point} (hF : Centre F α)
    (hG : Centre G β) (hCα : OnCircle C α) (hCβ : OnCircle C β) (h : Between F G C) :
    OnCircle C α ∧ OnCircle C β ∧ (∃ P : Point, OnCircle P β ∧ InsideCircle P α) ∧
      ∀ P : Point, OnCircle P β → ¬ OutsideCircle P α := by
  refine ⟨hCα, hCβ, ?_, fun P hP hout => ?_⟩
  · /- The straight line from G to a point B off FG meets `β` at X, off FG (System E,
       Intersections 5); FX is less than FG, GX [I. 20], that is FG, GC, which make FC. -/
    have hFG : F ≠ G := ne_of_between h
    obtain ⟨L, hF_L, hG_L⟩ := Postulate1 F G hFG
    obtain ⟨B, hB, -⟩ := exists_off_line hFG []
    have hB_L : ¬ OnLine B L := hB.off_line hF_L hG_L
    have hGB : G ≠ B := fun e => hB_L (e ▸ hG_L)
    obtain ⟨M, hG_M, hB_M⟩ := Postulate1 G B hGB
    obtain ⟨X, hXβ, hX_M, -⟩ := line_circle_beyond (centre_inside hG) hG_M hB_M hGB.symm
    have hX_L : ¬ OnLine X L := fun hX_L =>
      hB_L (line_unique (ne_of_centre_of_on hG hXβ) hX_M hG_M hX_L hG_L ▸ hB_M)
    have h20 : ‖F X‖ < ‖F G‖ + ‖G X‖ :=
      (BookI.Prop20 (Triangle.of_line hF_L hG_L hFG hX_L).bac).1
    rw [Definition15 hG hXβ hCβ, len_add_of_between h] at h20
    exact ⟨X, hXβ, inside_of_len_lt hF hCα h20⟩
  have hlt : ‖F G‖ + ‖G P‖ < ‖F P‖ := by
    rw [Definition15 hG hP hCβ, len_add_of_between h]
    exact Touching.len_lt_of_outside hF hCα hout
  exact lt_irrefl _ (len_lt_of_add_lt hlt)

/-- **Contact without, from the line of the centres.** If a common point C lies between the
centres F and G, no point P is within both circles: FP, PG together would be less than FC,
CG, which make FG, and so FG less than itself [I. 20]. -/
theorem Touching.externally_of_between {α β : Circle} {C F G : Point} (hF : Centre F α)
    (hG : Centre G β) (hCα : OnCircle C α) (hCβ : OnCircle C β) (h : Between F C G) :
    OnCircle C α ∧ OnCircle C β ∧ ∀ P : Point, InsideCircle P α → ¬ InsideCircle P β := by
  refine ⟨hCα, hCβ, fun P hPα hPβ => ?_⟩
  have h₁ : ‖F P‖ < ‖F C‖ := len_lt_of_inside hF hCα hPα
  have h₂ : ‖P G‖ < ‖C G‖ := by
    rw [len_symm P G, len_symm C G]; exact len_lt_of_inside hG hCβ hPβ
  have hlt : ‖F P‖ + ‖P G‖ < ‖F G‖ := by
    rw [← len_add_of_between h]
    refine lt_trans (add_lt_add_right _ h₁) ?_
    rw [add_comm ‖F C‖, add_comm ‖F C‖]
    exact add_lt_add_right _ h₂
  exact lt_irrefl _ (len_lt_of_add_lt hlt)

/-! ### Contact at the point and the whole-circle figures agree -/

/-- **Circles touch within at C exactly when they are so placed as wholes**, for any two
circles. -/
theorem Prop13.touchesInternally_iff {α β : Circle} {C : Point} :
    (OnCircle C α ∧ OnCircle C β ∧ (∃ P : Point, OnCircle P β ∧ InsideCircle P α) ∧
      ∀ P : Point, OnCircle P β → ¬ OutsideCircle P α) ↔ TouchesInternallyAt α β C := by
  constructor
  · /- From the whole circles to the point: what holds of every point of `β` holds of those
       near C, and the circles are two, for the point Q of `β` within `α` is not on `α`
       (System E, Generalities 4). -/
    intro h
    obtain ⟨hCα, hCβ, ⟨Q, hQβ, hQα⟩, hall⟩ := h
    have hαβ : ¬ SameCircle α β := fun h => inside_not_on hQα ((h Q).mpr hQβ)
    obtain ⟨γ, hγ⟩ := exists_circle_about C
    exact ⟨hCα, hCβ, hαβ, γ, hγ, fun P _ => hall P⟩
  · /- From the point to the whole circles, the centres taken by the rule that every circle
       has one: the inner circle has a point within the outer near C, and no point of it
       anywhere is outside the outer. Both are proved before III.11. -/
    intro h
    obtain ⟨F, hF⟩ := exists_centre α
    obtain ⟨G, hG⟩ := exists_centre β
    obtain ⟨γ, hγ⟩ := exists_circle_about C
    obtain ⟨P, -, hPβ, hPα⟩ := Touching.internal_minimum h hγ
    exact ⟨h.1, h.2.1, ⟨P, hPβ, hPα⟩, Touching.internal_within hF hG h⟩

/-- **Circles touch without at C exactly when they are so placed as wholes**, for any two
circles. -/
theorem Prop13.touchesExternally_iff {α β : Circle} {C : Point} :
    (OnCircle C α ∧ OnCircle C β ∧ ∀ P : Point, InsideCircle P α → ¬ InsideCircle P β) ↔
      TouchesExternallyAt α β C := by
  constructor
  · /- From the whole circles to the point: what holds of every point holds of those near
       C. And the circles are two: were they one, a point of a straight line joining two
       of its points would be within both [III. 2]. -/
    intro h
    obtain ⟨hCα, hCβ, hall⟩ := h
    obtain ⟨γ, hγ⟩ := exists_circle_about C
    refine ⟨hCα, hCβ, fun hs => ?_, γ, hγ, fun P _ => hall P⟩
    obtain ⟨D, hD, hDn⟩ := exists_point_on_circle β [C]
    have hCD : C ≠ D := fun e => hDn (by simp [e])
    obtain ⟨L, hC_L, hD_L⟩ := Postulate1 C D hCD
    obtain ⟨P, -, hCPD, -⟩ := exists_point_between hC_L hD_L hCD []
    exact hall P (Prop2 hCα ((hs D).mpr hD) P hCPD) (Prop2 hCβ hD P hCPD)
  · /- From the point to the whole circles, the centres taken by the rule: the point lies
       between the centres [III. 12], and then no point is within both. -/
    intro h
    obtain ⟨F, hF⟩ := exists_centre α
    obtain ⟨G, hG⟩ := exists_centre β
    exact Touching.externally_of_between hF hG h.1 h.2.1 (Prop12 hF hG h)

/-- The whole-circle figure of contact within gives contact within at the point: what holds
of every point of `β` holds of those near C. -/
theorem _root_.Elements.TouchesInternallyAt.of_whole {α β : Circle} {C : Point}
    (h : OnCircle C α ∧ OnCircle C β ∧ (∃ P : Point, OnCircle P β ∧ InsideCircle P α) ∧
      ∀ P : Point, OnCircle P β → ¬ OutsideCircle P α) : TouchesInternallyAt α β C :=
  Prop13.touchesInternally_iff.mp h

/-- The whole-circle figure of contact without gives contact without at the point. -/
theorem _root_.Elements.TouchesExternallyAt.of_whole {α β : Circle} {C : Point}
    (h : OnCircle C α ∧ OnCircle C β ∧ ∀ P : Point, InsideCircle P α → ¬ InsideCircle P β) :
    TouchesExternallyAt α β C :=
  Prop13.touchesExternally_iff.mp h

/-- **Circles that touch within at a point are so placed as wholes**: the inner circle has a
point within the outer, and no point of it is outside the outer. This is what Euclid reads
off his figure in III.11 and III.13, proved. -/
theorem _root_.Elements.TouchesInternallyAt.whole {α β : Circle} {C : Point}
    (h : TouchesInternallyAt α β C) :
    OnCircle C α ∧ OnCircle C β ∧ (∃ P : Point, OnCircle P β ∧ InsideCircle P α) ∧
      ∀ P : Point, OnCircle P β → ¬ OutsideCircle P α :=
  Prop13.touchesInternally_iff.mpr h

/-- **Circles that touch without at a point are so placed as wholes**: no point is within
both. This is what Euclid reads off his figure in III.13 ("outside ACK"), proved, from
III.12 and I.20. -/
theorem _root_.Elements.TouchesExternallyAt.whole {α β : Circle} {C : Point}
    (h : TouchesExternallyAt α β C) :
    OnCircle C α ∧ OnCircle C β ∧ ∀ P : Point, InsideCircle P α → ¬ InsideCircle P β :=
  Prop13.touchesExternally_iff.mpr h

/-! ### Definition III.3 does not tell contact within from contact without; the kinds are proved -/

/-- If `α` does not cross `β` at C, then near C no point of `α` is within `β`, or near C no
point of `α` is outside `β`. This is logic alone. -/
theorem Prop13.not_crossesAt {α β : Circle} {C : Point} (h : ¬ CrossesAt α β C) :
    Touching.Near C (fun P => OnCircle P α → ¬ InsideCircle P β) ∨
      Touching.Near C (fun P => OnCircle P α → ¬ OutsideCircle P β) := by
  refine Classical.byContradiction fun hn => h fun γ hγ => ⟨?_, ?_⟩
  · exact Classical.byContradiction fun hnone =>
      hn (Or.inl ⟨γ, hγ, fun P hPγ hPα hPβ => hnone ⟨P, hPγ, hPα, hPβ⟩⟩)
  · exact Classical.byContradiction fun hnone =>
      hn (Or.inr ⟨γ, hγ, fun P hPγ hPα hPβ => hnone ⟨P, hPγ, hPα, hPβ⟩⟩)

/-- **Two circles that meet at C, the one with no point within the other near C.** If near C
no point of `β` is within `α`, then `α` touches `β` within at C, `α` the inner, or the
circles touch without at C. F and G are the centres, two points [III. 5, III. 6]. C is on
the straight line FG: off it, a point P of `β` near C with the angle FGP less than FGC
(`Touching.near_arc_points`) would be nearer F than C is [I. 24], and so within `α`. And G
is not between F and C, for then `β` would touch `α` within at C
(`Prop13.internally_of_between`) and have points within it near C
(`Touching.internal_minimum`). So F is between G and C, or C between F and G, and I.20
gives the contact (`Prop13.internally_of_between`,
`Touching.externally_of_between`). -/
theorem Prop13.no_inside_cases {α β : Circle} {C : Point}
    (hCα : OnCircle C α) (hCβ : OnCircle C β) (hdiff : ¬ SameCircle α β)
    (hn : Touching.Near C (fun P => OnCircle P β → ¬ InsideCircle P α)) :
    TouchesInternallyAt β α C ∨ TouchesExternallyAt α β C := by
  obtain ⟨F, hF⟩ := exists_centre α
  obtain ⟨G, hG⟩ := exists_centre β
  have hFG : F ≠ G := fun e => Prop6.combined hdiff hCα hCβ ⟨hF, e ▸ hG⟩
  have hFC : F ≠ C := (ne_of_centre_of_on hF hCα).symm
  have hGC : G ≠ C := (ne_of_centre_of_on hG hCβ).symm
  obtain ⟨γ, hγ, hnear⟩ := hn
  obtain ⟨L, hF_L, hG_L⟩ := Postulate1 F G hFG
  have hC_L : OnLine C L := by
    refine Classical.byContradiction fun hC_L => ?_
    have hGFC : Triangle G F C := Triangle.of_line hG_L hF_L hFG.symm hC_L
    obtain ⟨P, hPβ, hPγ, hPC, hlt⟩ := (Touching.near_arc_points hG hCβ hGFC hγ).1
    exact hnear P hPγ hPβ (inside_of_len_lt hF hCα
      (BookI.Prop24 hGFC hPC.triangle rfl (Definition15 hG hCβ hPβ) hlt))
  rcases between_cases hFG hGC hFC hF_L hG_L hC_L with ho | ho | ho
  · obtain ⟨P, hPγ, hPβ, hPα⟩ := Touching.internal_minimum
      (TouchesInternallyAt.of_whole (Prop13.internally_of_between hF hG hCα hCβ ho)) hγ
    exact False.elim (hnear P hPγ hPβ hPα)
  · exact Or.inl (TouchesInternallyAt.of_whole
      (Prop13.internally_of_between hG hF hCβ hCα ho))
  · exact Or.inr (TouchesExternallyAt.of_whole
      (Touching.externally_of_between hF hG hCα hCβ ho))

/-- **Circles that touch at C touch there within, one way or the other, or without.**
Definition III.3 says only that they meet at C and do not cut one another there; Heath:
"*External* and *internal* contact are not distinguished in Euclid until III. 11, 12"
(vol. 2, p. 3). Not cutting, one of the circles does not cross the other at C: near C it has no
point within the other, or none outside it (`Prop13.not_crossesAt`). The second is
contact within; the first is contact within the other way, or contact without
(`Prop13.no_inside_cases`). -/
theorem _root_.Elements.CirclesTouchAt.cases {α β : Circle} {C : Point}
    (h : CirclesTouchAt α β C) :
    TouchesInternallyAt α β C ∨ TouchesInternallyAt β α C ∨ TouchesExternallyAt α β C := by
  have one : ∀ {α β : Circle}, OnCircle C α → OnCircle C β → ¬ SameCircle α β →
      ¬ CrossesAt β α C →
      TouchesInternallyAt α β C ∨ TouchesInternallyAt β α C ∨ TouchesExternallyAt α β C := by
    intro α β hCα hCβ hdiff hcross
    rcases Prop13.not_crossesAt hcross with hin | hout
    · exact Or.inr (Prop13.no_inside_cases hCα hCβ hdiff hin)
    · exact Or.inl ⟨hCα, hCβ, hdiff, hout⟩
  by_cases hβα : CrossesAt β α C
  · have hαβ : ¬ CrossesAt α β C := fun hc => h.2.2.2 ⟨h.1, h.2.1, h.2.2.1, hc, hβα⟩
    rcases one h.2.1 h.1 (fun hs => h.2.2.1 hs.symm) hαβ with hi | hi | he
    · exact Or.inr (Or.inl hi)
    · exact Or.inl hi
    · exact Or.inr (Or.inr he.symm)
  · exact one h.1 h.2.1 h.2.2.1 hβα

/-- Circles that touch at C within, one way or the other, or without, touch at C as
Definition III.3 says it: they meet there and do not cut one another there. -/
theorem _root_.Elements.CirclesTouchAt.of_cases {α β : Circle} {C : Point}
    (h : TouchesInternallyAt α β C ∨ TouchesInternallyAt β α C ∨ TouchesExternallyAt α β C) :
    CirclesTouchAt α β C :=
  h.elim (fun h => h.touch) (fun h => h.elim (fun h => h.touch.symm) (fun h => h.touch))

/-- **Circles touch at C exactly when they are placed as circles touching within or without
are**, for any two circles: Definition III.3, read at the point, and the whole-circle
figures agree. -/
theorem Prop13.circlesTouch_iff {α β : Circle} {C : Point} :
    ((OnCircle C α ∧ OnCircle C β ∧ (∃ P : Point, OnCircle P β ∧ InsideCircle P α) ∧
        ∀ P : Point, OnCircle P β → ¬ OutsideCircle P α) ∨
      (OnCircle C β ∧ OnCircle C α ∧ (∃ P : Point, OnCircle P α ∧ InsideCircle P β) ∧
        ∀ P : Point, OnCircle P α → ¬ OutsideCircle P β) ∨
      (OnCircle C α ∧ OnCircle C β ∧ ∀ P : Point, InsideCircle P α → ¬ InsideCircle P β)) ↔
      CirclesTouchAt α β C := by
  have h₁ := Prop13.touchesInternally_iff (α := α) (β := β) (C := C)
  have h₂ := Prop13.touchesInternally_iff (α := β) (β := α) (C := C)
  have h₃ := Prop13.touchesExternally_iff (α := α) (β := β) (C := C)
  exact ⟨fun h => CirclesTouchAt.of_cases ((or_congr h₁ (or_congr h₂ h₃)).mp h),
    fun h => (or_congr h₁ (or_congr h₂ h₃)).mpr h.cases⟩

/-! ### No common point but the point of contact

The edition's earlier statement of III.13, which took one point of contact and one common
point. It is more than Euclid's enunciation, and it follows from his proposition: by the
whole-circle figures, proved above, any common point of circles that touch is itself a
point of contact. -/

/-- **Circles touching within have no common point but the point of contact**, either circle
the inner. A common point B is a point of contact within, for no point of the inner circle
anywhere is outside the outer (`Touching.internal_within`); then III.13. -/
theorem Prop13.internally {B D : Point} {α β : Circle}
    (h : TouchesInternallyAt α β D ∨ TouchesInternallyAt β α D) (hBα : OnCircle B α)
    (hBβ : OnCircle B β) : B = D := by
  have one : ∀ {α β : Circle}, TouchesInternallyAt α β D → OnCircle B α → OnCircle B β →
      B = D := by
    intro α β h hBα hBβ
    obtain ⟨γ, hγ⟩ := exists_circle_about B
    have hB : TouchesInternallyAt α β B :=
      ⟨hBα, hBβ, h.2.2.1, γ, hγ, fun P _ => h.whole.2.2.2 P⟩
    exact (Prop13 (A := D) (C := D) (ACK := α)).1 (Or.inl h) (Or.inl hB)
  rcases h with h | h
  · exact one h hBα hBβ
  · exact one h hBβ hBα

/-- **Circles touching without have no common point but the point of contact.** A common
point C is a point of contact without, for no point anywhere is within both circles
(`TouchesExternallyAt.whole`); then III.13. -/
theorem Prop13.externally {A C : Point} {α β : Circle} (h : TouchesExternallyAt α β A)
    (hCα : OnCircle C α) (hCβ : OnCircle C β) : C = A := by
  obtain ⟨γ, hγ⟩ := exists_circle_about C
  have hC : TouchesExternallyAt α β C :=
    ⟨hCα, hCβ, h.2.2.1, γ, hγ, fun P _ => h.whole.2.2 P⟩
  exact (Prop13 (B := A) (D := A) (EBFD := β)).2 h hC

/-- **Circles that touch at a point have no other common point**: "the theorem that circles
touching at one point do not intersect anywhere else", which Heath says Euclid does
"practically assume" in III.11 to III.13 "without stating" (vol. 2, p. 3). The contact is within,
one way or the other, or without (`CirclesTouchAt.cases`). -/
theorem Prop13.common {α β : Circle} {C P : Point} (h : CirclesTouchAt α β C)
    (hPα : OnCircle P α) (hPβ : OnCircle P β) : P = C := by
  rcases h.cases with h | h | h
  · exact Prop13.internally (Or.inl h) hPα hPβ
  · exact Prop13.internally (Or.inr h) hPα hPβ
  · exact Prop13.externally h hPα hPβ

/-- **Circles cut one another at a common point C exactly when they are placed as circles
cutting one another are**: they meet at two points and each passes within the other. If
they are so placed and did not cut at C, they would touch there, and have no common point
but C. -/
theorem Prop13.circlesCut_iff {α β : Circle} {C : Point} (hCα : OnCircle C α)
    (hCβ : OnCircle C β) :
    (CirclesMeet α β ∧ (∃ P : Point, OnCircle P α ∧ InsideCircle P β) ∧
      ∃ P : Point, OnCircle P β ∧ InsideCircle P α) ↔ CirclesCutAt α β C := by
  constructor
  · intro h
    have hd : ¬ SameCircle α β := by
      intro hs
      obtain ⟨P, hPα, hPβ⟩ := h.2.1
      exact inside_not_on hPβ ((hs P).mp hPα)
    refine Classical.byContradiction fun hc => ?_
    obtain ⟨B, D, hBD, hBα, hBβ, hDα, hDβ⟩ := h.1
    have ht : CirclesTouchAt α β C := ⟨hCα, hCβ, hd, hc⟩
    exact hBD ((Prop13.common ht hBα hBβ).trans (Prop13.common ht hDα hDβ).symm)
  · exact CirclesCutAt.whole

end Elements.BookIII
