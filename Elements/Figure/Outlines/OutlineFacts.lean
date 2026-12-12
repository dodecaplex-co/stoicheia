import Elements.Figure.Outlines.Parity
import Elements.Figure.Lists

/-!
# Book Zero: facts about outlines, for the boundary bridges of brief 0013

The parity test `inside_iff` reads the inside of a simple loop along any good ray from a
point off its boundary. The boundary's vertices and good rays supply the elementary
incidence facts used below. For many contours, `depth_parity_eq` shows that off the boundary the
parity of the depth depends only on which points form it, not on the contours or their order.
Finally, `bounded_of_enclosure` puts the region inside any triangle enclosing its corners.

Nothing in Book Zero cites a proposition of the *Elements*. These proofs use neither
Postulate 5 nor superposition. Natural numbers count sides, crossing points and contours only.
-/

namespace Elements.Figures

open Tacit

namespace OutlineFacts





/-! ## The parity test, corners and good rays -/

/-- Off the boundary, any good ray tests interior membership by the parity of its crossing count. -/
theorem inside_iff {ps : List Point} (h : SimpleLoop ps) {X Q : Point}
    (hX : ¬ LoopBoundary ps X) (hQ : GoodRay ps X Q) :
    LoopInside ps X ↔ crossingCount ps X Q % 2 = 1 := by
  constructor
  · rintro ⟨_, R, hR, hodd⟩
    exact (Parity.parity_independent h hX hQ hR).trans hodd
  · intro hodd
    exact ⟨hX, Q, hQ, hodd⟩

/-- Every corner is on the boundary. -/
theorem vertex_boundary {ps : List Point} {V : Point} (hV : V ∈ ps) : LoopBoundary ps V := by
  obtain ⟨E, hE⟩ := outgoing_side hV
  exact ⟨(V, E), hE, Or.inl rfl⟩

/-- A ray along a straight line through no corner is good. -/
theorem good_of_line {ps : List Point} {X Z : Point} {L' : Line} (hXZ : X ≠ Z)
    (hXℓ : OnLine X L') (hZℓ : OnLine Z L') (hoff : ∀ V ∈ ps, ¬ OnLine V L') :
    GoodRay ps X Z :=
  ⟨hXZ, fun V hV ⟨M, hXM, hZM, hVM⟩ =>
    hoff V hV (by rw [← line_unique hXZ hXM hZM hXℓ hZℓ]; exact hVM)⟩

/-- A loop has a corner. -/
theorem exists_vertex {ps : List Point} (h : SimpleLoop ps) : ∃ V, V ∈ ps := by
  rcases ps with _ | ⟨V, _⟩
  · exact absurd h.1 (by simp)
  · exact ⟨V, List.mem_cons_self⟩



/-! ## The region off the boundary -/

/-- Off the boundary, the region is odd depth. -/
theorem region_off {F : Outline} {X : Point} (hX : ¬ F.Boundary X) :
    F.Region X ↔ F.depth X % 2 = 1 := by
  unfold Outline.Region Outline.Inside
  simp only [hX, false_or, not_false_eq_true, true_and]

/-! ## The crossings of one good ray, as points of the boundary -/

/-- The point where a ray crosses a side, if it does. -/
noncomputable def crossPt (X Q : Point) (t : Point × Point) : Option Point := by
  classical
  exact if h : RayCrosses X Q t then some (Classical.choose h) else none

/-- A selected crossing point lies on the ray and strictly inside the edge. -/
theorem cross_pt_some {X Q P : Point} {t : Point × Point} (h : crossPt X Q t = some P) :
    OnRay P X Q ∧ Between t.1 P t.2 := by
  classical
  unfold crossPt at h
  split at h
  · rename_i hc
    obtain rfl := Option.some.inj h
    exact Classical.choose_spec hc
  · exact absurd h (by simp)

/-- A crossing point exists exactly when the ray crosses the edge. -/
theorem cross_pt_is_some {X Q : Point} {t : Point × Point} :
    (crossPt X Q t).isSome ↔ RayCrosses X Q t := by
  classical
  unfold crossPt
  split
  · rename_i hc
    exact iff_of_true rfl hc
  · rename_i hc
    exact iff_of_false (by simp) hc

/-- A side whose first end is off a straight line meets it strictly within the side at one point at most. -/
theorem cross_unique {P P' : Point} {L' : Line} {t : Point × Point} (ht : ¬ OnLine t.1 L')
    (hP : OnLine P L') (hP' : OnLine P' L') (h₁ : Between t.1 P t.2) (h₂ : Between t.1 P' t.2) :
    P = P' := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨N, hN₁, hN₂⟩ := Postulate1 t.1 t.2 (ne_of_between_ends h₁)
  exact ht ((line_unique hne hP hP' (on_line_of_between_ends h₁ hN₁ hN₂)
    (on_line_of_between_ends h₂ hN₁ hN₂)) ▸ hN₁)

/-- The unique intersection on the ray is the selected crossing point. -/
theorem cross_pt_eq {X Q P : Point} {L' : Line} (hXℓ : OnLine X L') (hQℓ : OnLine Q L')
    {t : Point × Point} (ht : ¬ OnLine t.1 L') (hP : OnRay P X Q) (hb : Between t.1 P t.2) :
    crossPt X Q t = some P := by
  obtain ⟨P', hP'⟩ := Option.isSome_iff_exists.mp (cross_pt_is_some.mpr ⟨P, hP, hb⟩)
  obtain ⟨hr, hb'⟩ := cross_pt_some hP'
  rw [hP', cross_unique ht (hr.onLine hXℓ hQℓ) (hP.onLine hXℓ hQℓ) hb' hb]

/-- The crossing points of a loop are as many as its crossings. -/
theorem cross_pts_length (ps : List Point) (X Q : Point) :
    ((sides ps).filterMap (crossPt X Q)).length = crossingCount ps X Q := by
  classical
  unfold crossingCount
  rw [List.length_filterMap_eq_countP, List.countP_eq_length_filter]
  congr 1
  exact List.filter_congr fun t _ => Bool.eq_iff_iff.mpr (by
    rw [cross_pt_is_some]
    simp)

/-- **One good ray for a whole figure.** From a point off the boundary, along a straight line
through no corner of any contour, the crossing points of all the contours, listed contour by
contour, are without repetition and are exactly the points of the ray on the boundary; their
number has the parity of the depth. A crossing point is strictly within its side, so on no other
side of its contour, and on no other contour, which it could meet only at a corner. -/
theorem family_count (K : Outline) {X Q : Point} {L' : Line} (hXQ : X ≠ Q) (hXℓ : OnLine X L')
    (hQℓ : OnLine Q L') (hK : ∀ ps ∈ K.loops, ∀ V ∈ ps, ¬ OnLine V L')
    (hX : ¬ K.Boundary X) :
    K.depth X % 2 = (K.loops.flatMap fun ps => (sides ps).filterMap (crossPt X Q)).length % 2 ∧
      (∀ P, P ∈ (K.loops.flatMap fun ps => (sides ps).filterMap (crossPt X Q)) ↔
        OnRay P X Q ∧ K.Boundary P) ∧
      (K.loops.flatMap fun ps => (sides ps).filterMap (crossPt X Q)).Nodup := by
  classical
  have hgood : ∀ ps ∈ K.loops, GoodRay ps X Q :=
    fun ps hps => good_of_line hXQ hXℓ hQℓ (hK ps hps)
  have hoffX : ∀ ps ∈ K.loops, ¬ LoopBoundary ps X := fun ps hps hb => hX ⟨ps, hps, hb⟩
  refine ⟨?_, fun P => ?_, ?_⟩
  · have hd : K.depth X =
        (K.loops.filter fun ps => decide (crossingCount ps X Q % 2 = 1)).length := by
      unfold Outline.depth
      congr 1
      exact List.filter_congr fun ps hps => by
        simp only [decide_eq_decide]
        exact inside_iff (K.simple ps hps) (hoffX ps hps) (hgood ps hps)
    rw [hd, ← List.countP_eq_length_filter,
      count_p_odd_sum K.loops (fun ps => crossingCount ps X Q % 2 = 1)
        (fun ps => crossingCount ps X Q) (fun _ _ => Iff.rfl), List.length_flatMap]
    congr 2
    exact List.map_congr_left fun ps _ => (cross_pts_length ps X Q).symm
  · constructor
    · intro hP
      obtain ⟨ps, hps, hP⟩ := List.mem_flatMap.mp hP
      obtain ⟨t, ht, hPt⟩ := List.mem_filterMap.mp hP
      obtain ⟨hr, hb⟩ := cross_pt_some hPt
      exact ⟨hr, ps, hps, t, ht, Or.inr (Or.inr hb)⟩
    · rintro ⟨hr, ps, hps, t, ht, hPt⟩
      have hPℓ : OnLine P L' := hr.onLine hXℓ hQℓ
      have h₁ : ¬ OnLine t.1 L' := hK ps hps _ (LoopFacts.side_mem ht).1
      have h₂ : ¬ OnLine t.2 L' := hK ps hps _ (LoopFacts.side_mem ht).2
      have hb : Between t.1 P t.2 := by
        rcases hPt with e | e | hb
        · exact absurd (e ▸ hPℓ) h₁
        · exact absurd (e ▸ hPℓ) h₂
        · exact hb
      exact List.mem_flatMap.mpr ⟨ps, hps,
        List.mem_filterMap.mpr ⟨t, ht, cross_pt_eq hXℓ hQℓ h₁ hr hb⟩⟩
  · refine nodup_flat_map_of _ _ (fun ps hps => ?_) ?_
    · refine nodup_filter_map_of _ _ ?_
      refine (LoopFacts.sides_nodup (K.simple ps hps).2.1).imp_of_mem ?_
      intro a b ha hb hab x hxa hxb
      obtain ⟨-, hxa'⟩ := cross_pt_some hxa
      obtain ⟨-, hxb'⟩ := cross_pt_some hxb
      rcases (Parity.side_meet (K.simple ps hps) ha hb hab x (Or.inr (Or.inr hxa'))
          (Or.inr (Or.inr hxb'))).1 with e | e
      · exact ne_of_between hxa' e.symm
      · exact ne_of_between (between_symm hxa') e.symm
    · refine K.compatible.imp_of_mem ?_
      intro ps qs hps hqs hc x hx hx'
      obtain ⟨t, ht, htx⟩ := List.mem_filterMap.mp hx
      obtain ⟨u, hu, hux⟩ := List.mem_filterMap.mp hx'
      obtain ⟨hr, hbt⟩ := cross_pt_some htx
      obtain ⟨-, hbu⟩ := cross_pt_some hux
      have hxℓ : OnLine x L' := hr.onLine hXℓ hQℓ
      rcases hc.1 x ⟨t, ht, Or.inr (Or.inr hbt)⟩ ⟨u, hu, Or.inr (Or.inr hbu)⟩ with e | e
      · exact hK ps hps x e hxℓ
      · exact hK qs hqs x e hxℓ

/-- **The same boundary, the same depth parity, off the boundary.** From a point off it, one
good ray, through no corner of either description, crosses the boundary at the same points;
each description counts each of them once. -/
theorem depth_parity_eq (F G : Outline) (h : ∀ X, F.Boundary X ↔ G.Boundary X) {X : Point}
    (hX : ¬ F.Boundary X) : F.depth X % 2 = G.depth X % 2 := by
  have hXG : ¬ G.Boundary X := fun hg => hX ((h X).mpr hg)
  let vs : List Point := F.loops.flatten ++ G.loops.flatten
  have hXv : ∀ V ∈ vs, X ≠ V := by
    intro V hV e
    rcases List.mem_append.mp hV with hV | hV
    · obtain ⟨ps, hps, hVp⟩ := List.mem_flatten.mp hV
      exact hX ⟨ps, hps, e ▸ vertex_boundary hVp⟩
    · obtain ⟨ps, hps, hVp⟩ := List.mem_flatten.mp hV
      exact hXG ⟨ps, hps, e ▸ vertex_boundary hVp⟩
  obtain ⟨ps₀, hps₀⟩ : ∃ ps, ps ∈ F.loops := List.exists_mem_of_ne_nil _ F.ne
  obtain ⟨A, -, B, -, C, -, hABC⟩ := LoopFacts.simple_frame (F.simple ps₀ hps₀)
  let line (V : Point) : Line := Classical.choose (collinear_of_two X V)
  have hline (V : Point) : OnLine X (line V) ∧ OnLine V (line V) :=
    Classical.choose_spec (collinear_of_two X V)
  obtain ⟨L₀, hXL₀⟩ := exists_line_through X
  obtain ⟨Q, -, hQ⟩ := triangle_point_avoiding hABC (L₀ :: vs.map line)
  have hXQ : X ≠ Q := fun e => hQ L₀ List.mem_cons_self (e ▸ hXL₀)
  obtain ⟨ℓ, hXℓ, hQℓ⟩ := Postulate1 X Q hXQ
  have hoff : ∀ V ∈ vs, ¬ OnLine V ℓ := by
    intro V hV hVℓ
    apply hQ (line V) (List.mem_cons_of_mem _ (List.mem_map_of_mem hV))
    rw [line_unique (hXv V hV) (hline V).1 (hline V).2 hXℓ hVℓ]
    exact hQℓ
  have hF : ∀ ps ∈ F.loops, ∀ V ∈ ps, ¬ OnLine V ℓ := fun ps hps V hV =>
    hoff V (List.mem_append_left _ (List.mem_flatten.mpr ⟨ps, hps, hV⟩))
  have hG : ∀ ps ∈ G.loops, ∀ V ∈ ps, ¬ OnLine V ℓ := fun ps hps V hV =>
    hoff V (List.mem_append_right _ (List.mem_flatten.mpr ⟨ps, hps, hV⟩))
  obtain ⟨dF, mF, nF⟩ := family_count F hXQ hXℓ hQℓ hF hX
  obtain ⟨dG, mG, nG⟩ := family_count G hXQ hXℓ hQℓ hG hXG
  have hperm := (List.perm_ext_iff_of_nodup nF nG).mpr fun P => by
    rw [mF, mG, h P]
  rw [dF, dG, hperm.length_eq]



/-! ## The region lies within a triangle about the corners

What follows does not use Postulate 5. It shows that the region of an outline lies within
any triangle that holds every corner (`bounded_of_enclosure`). -/

/-- A point of a straight line off finitely many other straight lines. -/
theorem line_point_avoiding (L : Line) (ls : List Line) (hls : ∀ M ∈ ls, M ≠ L) :
    ∃ Y, OnLine Y L ∧ ∀ M ∈ ls, ¬ OnLine Y M := by
  classical
  let meet (M : Line) : Option Point :=
    if h : ∃ P, OnLine P L ∧ OnLine P M then some (Classical.choose h) else none
  obtain ⟨Y, hYL, hY⟩ := exists_point_on_line L (ls.filterMap meet)
  refine ⟨Y, hYL, fun M hM hYM => hY (List.mem_filterMap.mpr ⟨M, hM, ?_⟩)⟩
  have h : ∃ P, OnLine P L ∧ OnLine P M := ⟨Y, hYL, hYM⟩
  have hP := Classical.choose_spec h
  have e : Classical.choose h = Y := Classical.byContradiction fun hne =>
    hls M hM (line_unique hne hP.2 hYM hP.1 hYL)
  simp only [meet, h, ↓reduceDIte, e]

/-- **A ray away from a straight line.** From a point that is no given corner, on a straight
line or beyond it from R, a ray through no given corner whose points are none of them on R's
side. From a point on the line, aim at a point on the far side; from a point beyond it, aim
straight away from a point of the line. -/
theorem away_ray {R : Point} {L : Line} (hR : ¬ OnLine R L) {X : Point}
    (hX : ¬ SameSide X R L) (vs : List Point) (hXv : ∀ V ∈ vs, X ≠ V) :
    ∃ Q, GoodRay vs X Q ∧ ∀ P, OnRay P X Q → ¬ SameSide P R L := by
  let line (V : Point) : Line := Classical.choose (collinear_of_two X V)
  have hline (V : Point) : OnLine X (line V) ∧ OnLine V (line V) :=
    Classical.choose_spec (collinear_of_two X V)
  by_cases hXL : OnLine X L
  · obtain ⟨R', hR'R, -⟩ := exists_point_opposite_side hR []
    have hR'L : ¬ OnLine R' L := hR'R.1
    obtain ⟨A, B, C, hin, hcl⟩ := small_triangle [(R', L)] fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact same_side_refl hR'L
    obtain ⟨Q, hQin, hQav⟩ := triangle_point_avoiding hin.1.symm.triangle.cab (vs.map line)
    have hQR' : SameSide Q R' L := hcl Q (Or.inl hQin) (R', L) (List.mem_singleton_self _)
    have hQL : ¬ OnLine Q L := not_on_line_of_same_side hQR'
    have hXQ : X ≠ Q := fun e => hQL (e ▸ hXL)
    obtain ⟨ℓ, hXℓ, hQℓ⟩ := Postulate1 X Q hXQ
    refine ⟨Q, ⟨hXQ, fun V hV ⟨M, hXM, hQM, hVM⟩ => ?_⟩, fun P hP hPR => ?_⟩
    · apply hQav (line V) (List.mem_map_of_mem hV)
      rw [line_unique (hXv V hV) (hline V).1 (hline V).2 hXM hVM]
      exact hQM
    · have hPs : SameSide P Q L := (Parity.onRay_iff_sameSide hXQ hXℓ hQℓ hXL hQL
        (hP.onLine hXℓ hQℓ) hP.2.1).mp hP
      exact hR'R.2.2 (same_side_trans hQR' (same_side_trans hPs hPR))
  · have hls : ∀ M ∈ vs.map line, M ≠ L := by
      intro M hM e
      obtain ⟨V, -, rfl⟩ := List.mem_map.mp hM
      exact hXL (e ▸ (hline V).1)
    obtain ⟨Y, hYL, hYav⟩ := line_point_avoiding L (vs.map line) hls
    have hYX : Y ≠ X := fun e => hXL (e ▸ hYL)
    obtain ⟨Q, hYXQ⟩ := produce hYX
    have hXQ : X ≠ Q := (ne_of_between (between_symm hYXQ)).symm
    refine ⟨Q, ⟨hXQ, fun V hV ⟨M, hXM, hQM, hVM⟩ => ?_⟩, fun P hP hPR => ?_⟩
    · apply hYav (line V) (List.mem_map_of_mem hV)
      rw [line_unique (hXv V hV) (hline V).1 (hline V).2 hXM hVM]
      exact on_line_of_between (between_symm hYXQ) hQM hXM
    · have hXP : SameSide X P L := pasch2 (hP.between hYXQ) hYL hXL
      exact hX (same_side_trans (same_side_symm hXP) hPR)

/-- **Inside a loop whose corners are on one side of a straight line** is on that side: from a
point elsewhere, a good ray away from the line crosses no side. -/
theorem inner_side {ps : List Point} (h : SimpleLoop ps) {R : Point} {L : Line}
    (hR : ¬ OnLine R L) (hV : ∀ V ∈ ps, SameSide V R L) {X : Point} (hi : LoopInside ps X) :
    SameSide X R L := by
  refine Classical.byContradiction fun hXR => ?_
  obtain ⟨Q, hQ, hray⟩ := away_ray hR hXR ps fun V hV e => hi.1 (e ▸ vertex_boundary hV)
  have h0 : crossingCount ps X Q = 0 := LoopFacts.crossing_count_eq_zero fun t ht ⟨P, hP, hb⟩ =>
    hray P hP (same_side_between hb (hV _ (LoopFacts.side_mem ht).1)
      (hV _ (LoopFacts.side_mem ht).2))
  have hodd := (inside_iff h hi.1 hQ).mp hi
  omega

/-- **The region lies within any triangle that holds every corner.** A boundary point lies
between two corners, or is one; a point inside some contour is on the inner side of each of the
triangle's straight lines, since that contour's corners are (`inner_side`). Postulate 5 is not
used here. -/
theorem bounded_of_enclosure (F : Outline) {A B C : Point}
    (hin : ∀ ps ∈ F.loops, ∀ V ∈ ps, InsideTriangle V A B C) :
    ∀ X : Point, F.Region X → InsideTriangle X A B C := by
  classical
  intro X hX
  rcases hX with ⟨ps, hps, s, hs, hXs⟩ | ⟨-, hodd⟩
  · have h₁ := hin ps hps _ (LoopFacts.side_mem hs).1
    have h₂ := hin ps hps _ (LoopFacts.side_mem hs).2
    rcases hXs with e | e | hb
    · exact e ▸ h₁
    · exact e ▸ h₂
    · exact Extreme.between_triangle_open h₁.1.symm.triangle.cab (Or.inl h₁) h₂ hb
  · obtain ⟨ps, hps, hi⟩ : ∃ ps ∈ F.loops, LoopInside ps X := by
      refine Classical.byContradiction fun hno => ?_
      have h0 : F.depth X = 0 := by
        unfold Outline.depth
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro ps hps hi
        exact hno ⟨ps, hps, by simpa using hi⟩
      rw [h0] at hodd
      exact absurd hodd (by decide)
    have h := F.simple ps hps
    obtain ⟨V₀, hV₀⟩ := exists_vertex h
    have hV₀in := hin ps hps V₀ hV₀
    obtain ⟨L₁, hB₁, hC₁⟩ := Postulate1 B C hV₀in.1.1
    obtain ⟨L₂, hC₂, hA₂⟩ := Postulate1 C A hV₀in.2.1.1
    obtain ⟨L₃, hA₃, hB₃⟩ := Postulate1 A B hV₀in.2.2.1
    have off : ∀ {P Q : Point} {L : Line}, SameSide P Q L → ¬ OnLine Q L :=
      fun h => not_on_line_of_same_side (same_side_symm h)
    exact ⟨SameSideOf.of_line hV₀in.1.1 hB₁ hC₁ (inner_side h (off (hV₀in.1.sameSide hB₁ hC₁))
        (fun V hV => (hin ps hps V hV).1.sameSide hB₁ hC₁) hi),
      SameSideOf.of_line hV₀in.2.1.1 hC₂ hA₂ (inner_side h
        (off (hV₀in.2.1.sameSide hC₂ hA₂)) (fun V hV => (hin ps hps V hV).2.1.sameSide hC₂ hA₂) hi),
      SameSideOf.of_line hV₀in.2.2.1 hA₃ hB₃ (inner_side h
        (off (hV₀in.2.2.sameSide hA₃ hB₃)) (fun V hV => (hin ps hps V hV).2.2.sameSide hA₃ hB₃)
        hi)⟩

end OutlineFacts

end Elements.Figures
