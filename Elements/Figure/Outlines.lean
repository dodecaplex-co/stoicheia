import Elements.Foundations.Figures
import Elements.Figure.Basics
import Elements.Figure.Rectilineal
import Elements.Figure.Outlines.LoopFacts
import Elements.Figure.Outlines.Parity
import Elements.Figure.Outlines.OutlineFacts
import Elements.Figure.Sides
import Elements.Figure.Angles
import Elements.Figure.Lists

/-!
# Book Zero: the region of an outline, and its boundary

Brief 0013's ray parity (section 2, and steps D1, D3 and D4 of its route: section 8, "Ray
parity and the region"), with the proofs; the words are in `Foundations/Figures.lean`. A
point off the boundary has a good ray (`good_ray_exists`, D1), and two good rays give one
parity (`Parity.parity_independent`, D3). The crossing count of any good ray therefore
decides interior membership (`OutlineFacts.inside_iff`). The bridges tie the region to the
edition's other words and to the boundary:

* a triangle's outline encloses its closed triangle (`triangle_region`), and a convex
  outline's region is its `ConvexRegion` (`convex_loop_region`);
* the same boundary gives the same region, however it is listed, read or split into
  contours (`same_boundary_region`).

The proofs depart from the brief's route where it helps, each departure described where it
happens: two rays are compared through the angle between them (`Outlines/Parity.lean`); the
triangle and convex bridges follow from crossing counts, without D3
(`Outlines/LoopFacts.lean`); and the same boundary gives the same region by counting one
ray's crossings as points of the boundary (`OutlineFacts.depth_parity_eq`). Nothing in Book
Zero cites a proposition of the *Elements*, and nothing here uses Postulate 5 or
superposition.
-/

namespace Elements.Figures

/-- Every point off a simple boundary admits a ray avoiding all its vertices. -/
theorem good_ray_exists {ps : List Point} (h : SimpleLoop ps) {X : Point}
    (hX : ¬ LoopBoundary ps X) : ∃ Q : Point, GoodRay ps X Q := by
  /- Every corner starts a side, so is on the boundary, and is not X. A point of a frame of
  three corners from simplicity, off the straight lines joining X to the corners, gives the ray
  (`Parity.good_ray_avoiding`). -/
  have hXps : X ∉ ps := by
    intro hXV
    obtain ⟨E, hE⟩ := outgoing_side hXV
    exact hX ⟨(X, E), hE, Or.inl rfl⟩
  obtain ⟨Q, hQ, -⟩ := Parity.good_ray_avoiding h hXps []
  exact ⟨Q, hQ⟩

/-- A triangle's outline encloses exactly its existing closed triangle. -/
theorem triangle_region {A B C : Point} (h : Triangle A B C) :
    SimpleLoop [A, B, C] ∧
      ∀ X : Point, LoopRegion [A, B, C] X ↔ OnOrInsideTriangle X A B C := by
  /- A triangle's corners make a convex outline, whose closed region is the closed
  triangle (`closed_triangle_sides`). From a point inside it a good ray crosses one side;
  from a point outside, none or two. -/
  have hc := Extreme.triangle_outline h
  have hsimple := LoopFacts.convex_simple hc
  refine ⟨hsimple, fun X => ?_⟩
  rw [← LoopFacts.triangle_convexRegion h]
  constructor
  · rintro (hb | ⟨hXb, Q, hQ, hodd⟩)
    · exact LoopFacts.convex_boundary_region hc hb
    · refine Classical.byContradiction fun hX => ?_
      rcases LoopFacts.convex_count_outside hc hX hXb hQ with h0 | h2
      · rw [h0] at hodd
        exact absurd hodd (by decide)
      · rw [h2] at hodd
        exact absurd hodd (by decide)
  · intro hX
    by_cases hXb : LoopBoundary [A, B, C] X
    · exact Or.inl hXb
    · obtain ⟨Q, hQ⟩ := good_ray_exists hsimple hXb
      exact Or.inr ⟨hXb, Q, hQ, by rw [LoopFacts.convex_count_inside hc hX hXb hQ]⟩

/-- A single contour has exactly its loop's region. -/
theorem single_region (ps : List Point) (h : SimpleLoop ps) (X : Point) :
    (singleOutline ps h).Region X ↔ LoopRegion ps X := by
  /- With one contour, the boundary is its boundary, and the depth is one exactly when
  the point is inside it. -/
  have hb : (singleOutline ps h).Boundary X ↔ LoopBoundary ps X := by
    simp [Outline.Boundary, singleOutline]
  have hd : (singleOutline ps h).depth X % 2 = 1 ↔ LoopInside ps X := by
    unfold Outline.depth
    by_cases hi : LoopInside ps X <;> simp [singleOutline, hi]
  unfold Outline.Region Outline.Inside LoopRegion
  rw [hb, hd]
  constructor
  · rintro (hb | ⟨-, hi⟩)
    · exact Or.inl hb
    · exact Or.inr hi
  · rintro (hb | hi)
    · exact Or.inl hb
    · exact Or.inr ⟨hi.1, hi⟩

/-- A strictly convex outline is simple, and its loop region is exactly the
intersection of its inward closed sides. -/
theorem convex_loop_region {cs : List Point} (h : ConvexOutline cs) :
    SimpleLoop cs ∧ ∀ X : Point, LoopRegion cs X ↔ ConvexRegion cs X := by
  /- Two sides meet only at a common end, each other corner being strictly on one side of
  a side's straight line. A boundary point is in the region. From a point strictly inside,
  a good ray crosses exactly one side; from a point outside the region, none or two. -/
  have hsimple := LoopFacts.convex_simple h
  refine ⟨hsimple, fun X => ⟨?_, ?_⟩⟩
  · rintro (hb | ⟨hXb, Q, hQ, hodd⟩)
    · exact LoopFacts.convex_boundary_region h hb
    · refine Classical.byContradiction fun hX => ?_
      rcases LoopFacts.convex_count_outside h hX hXb hQ with h0 | h2
      · rw [h0] at hodd
        exact absurd hodd (by decide)
      · rw [h2] at hodd
        exact absurd hodd (by decide)
  · intro hX
    by_cases hXb : LoopBoundary cs X
    · exact Or.inl hXb
    · obtain ⟨Q, hQ⟩ := good_ray_exists hsimple hXb
      exact Or.inr ⟨hXb, Q, hQ, by rw [LoopFacts.convex_count_inside h hX hXb hQ]⟩

/-- The same boundary describes the same region, regardless of its listing,
orientations, starting vertices or decomposition into simple contours. -/
theorem same_boundary_region (F G : Outline)
    (h : ∀ X : Point, F.Boundary X ↔ G.Boundary X) :
    ∀ X : Point, F.Region X ↔ G.Region X := by
  /- Off the boundary, the depth has the parity of the crossings of one good ray, through no
  corner of either description. Each crossing is a point of the boundary, read as a point set,
  strictly within exactly one side of one contour, however the sides are subdivided; so both
  descriptions count the same points. -/
  intro X
  by_cases hX : F.Boundary X
  · exact ⟨fun _ => Or.inl ((h X).mp hX), fun _ => Or.inl hX⟩
  · have hXG : ¬ G.Boundary X := fun hg => hX ((h X).mpr hg)
    rw [OutlineFacts.region_off hX, OutlineFacts.region_off hXG,
      OutlineFacts.depth_parity_eq F G h hX]

end Elements.Figures
