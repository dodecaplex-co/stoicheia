import Elements.Figure.Outlines
import Elements.Figure.Content
import Elements.Figure.Convex.Area
import Elements.Figure.Arrangements.ArrangementFacts
import Elements.Figure.Arrangements.CoverFacts
import Elements.Figure.Arrangements.Diagonal
import Elements.Figure.Divisions.DivisionFacts

/-!
# Book Zero: from side lines to a division of an outline

Brief 0013's route to a division selects cells of a finite arrangement (section 8, "The
arrangement and general division"). Its statements are here, with their proofs:

* **D2.** Finitely many points with a triangle among them lie in a convex cell, grown one
  point at a time; it need not be their hull (`convex_enclosure`).
* **D9, the enclosure.** So the whole region of an outline lies strictly inside a cell
  (`outline_enclosure`).
* **D8.** The straight lines of the outline's sides (`outline_side_lines`) cut that cell
  into cells with disjoint insides, each off every side line (`convex_arrangement`).
* **D9, the selection.** An outline's parity is constant inside each cell
  (`outline_cell_constant`), and the cells with a point of their inside within the figure
  make up exactly its closed region, holes, cuts and contacts at corners included
  (`outline_cells_cover`). Their fans divide the outline (`division_exists`, in
  `Divisions.lean`).

The existence theorem `good_ray_exists` supplies good rays, and
`Parity.parity_independent` shows that their crossing counts have the same parity.
The selection examines no sector at a corner: from a point of the boundary
it slides to an ordinary point of a side, and across it (`CoverFacts.boundary_filled`;
brief 0013, section 8, "The routes taken", D9).

Nothing in Book Zero cites a proposition of the *Elements*.
-/

namespace Elements.Figures

/-- Finitely many points containing a triangle lie in a convex cell. -/
theorem convex_enclosure (ps : List Point)
    (h : ∃ A ∈ ps, ∃ B ∈ ps, ∃ C ∈ ps, Triangle A B C) :
    ∃ P : ConvexCell, ∀ V ∈ ps, P.Region V := by
  /- Begin with the triangle, a convex outline, and add the points one after another
  (`Arrangement.enclose_list`, by `Arrangement.insert_point`): each time, a convex outline
  holding the region before and the new point. Its corners need not be among the points. -/
  obtain ⟨A, -, B, -, C, -, hABC⟩ := h
  obtain ⟨ds, hds, -, hps⟩ := Arrangement.enclose_list ps (Extreme.triangle_outline hABC)
  exact ⟨⟨ds, hds⟩, hps⟩

/-- **A simple loop whose corners lie in a convex cell stays in that cell**: boundary
points lie on sides between corners (`convex_region_between`), and a point outside the
cell has a good ray crossing no side (`Arrangement.outside_ray`), contradicting odd
crossing parity (`Parity.parity_independent`). -/
theorem loop_in_convex {ps : List Point} (hs : SimpleLoop ps) {P : ConvexCell}
    (hV : ∀ V ∈ ps, P.Region V) {X : Point} (hX : LoopRegion ps X) : P.Region X := by
  rcases hX with ⟨s, hs', hXs⟩ | ⟨hXb, R, hR, hodd⟩
  · have h₁ := hV _ (LoopFacts.side_mem hs').1
    have h₂ := hV _ (LoopFacts.side_mem hs').2
    rcases hXs with rfl | rfl | hb
    · exact h₁
    · exact h₂
    · exact convex_region_between P.convex h₁ h₂ hb
  · refine Classical.byContradiction fun hout => ?_
    obtain ⟨Q, hQ, h0⟩ := Arrangement.outside_ray P.convex hV hout
    have hpar := Parity.parity_independent hs hXb hQ hR
    rw [h0, hodd] at hpar
    exact absurd hpar (by decide)

/-- An outline's whole region lies strictly inside an enclosing cell. -/
theorem outline_enclosure (F : Outline) :
    ∃ P : ConvexCell, ∀ X : Point, F.Region X → P.Core X := by
  classical
  /- A convex cell holding every corner of every contour (`convex_enclosure`), three of them
  making a triangle by simplicity (`LoopFacts.simple_frame`). -/
  obtain ⟨ps₀, hps₀⟩ := List.exists_mem_of_ne_nil F.loops F.ne
  obtain ⟨A, hA, B, hB, C, hC, hABC⟩ := LoopFacts.simple_frame (F.simple ps₀ hps₀)
  have hm {V : Point} {ps : List Point} (hps : ps ∈ F.loops) (hV : V ∈ ps) :
      V ∈ F.loops.flatten := List.mem_flatten.mpr ⟨ps, hps, hV⟩
  obtain ⟨P₀, hP₀⟩ := convex_enclosure F.loops.flatten
    ⟨A, hm hps₀ hA, B, hm hps₀ hB, C, hm hps₀ hC, hABC⟩
  /- The figure lies in its region: each contour's corners lie in P₀, so its whole
  loop region does (`loop_in_convex`). -/
  have hin : ∀ X : Point, F.Region X → P₀.Region X := by
    rintro X (⟨ps, hps, hb⟩ | ⟨-, hd⟩)
    · exact loop_in_convex (F.simple ps hps) (fun V hV => hP₀ V (hm hps hV)) (Or.inl hb)
    · have hpos : 0 < F.depth X := by omega
      unfold Outline.depth at hpos
      obtain ⟨ps, hps⟩ := List.exists_mem_of_length_pos hpos
      rw [List.mem_filter] at hps
      exact loop_in_convex (F.simple ps hps.1) (fun V hV => hP₀ V (hm hps.1 hV))
        (Or.inr (of_decide_eq_true hps.2))
  /- A larger cell has that whole region inside it (`Arrangement.strict_enclosure`). -/
  obtain ⟨P, hP⟩ := Arrangement.strict_enclosure P₀
  exact ⟨P, fun X hX => hP X (hin X hX)⟩

/-- The supporting straight lines of every contour side form a finite list. -/
theorem outline_side_lines (F : Outline) :
    ∃ ls : List Line, ∀ L : Line, L ∈ ls ↔
      ∃ ps ∈ F.loops, ∃ s ∈ sides ps, OnLine s.1 L ∧ OnLine s.2 L := by
  /- The two ends of a side of a simple contour differ, so one straight line holds both; list
  that line for each side of each contour. -/
  let line (s : Point × Point) : Line := Classical.choose (collinear_of_two s.1 s.2)
  have hline (s : Point × Point) : OnLine s.1 (line s) ∧ OnLine s.2 (line s) :=
    Classical.choose_spec (collinear_of_two s.1 s.2)
  refine ⟨F.loops.flatMap (fun ps => (sides ps).map line), fun L => ?_⟩
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨ps, hps, s, hs, rfl⟩
    exact ⟨ps, hps, s, hs, hline s⟩
  · rintro ⟨ps, hps, s, hs, h₁, h₂⟩
    have hne := (F.simple ps hps).2.2.1 s hs
    exact ⟨ps, hps, s, hs, Tacit.line_unique hne (hline s).1 (hline s).2 h₁ h₂⟩

/-- Cutting a convex cell by finitely many straight lines preserves its exact
closed region and gives cells with disjoint interiors, each off every cut line. -/
theorem convex_arrangement (P : ConvexCell) (ls : List Line) :
    ∃ qs : List ConvexCell, qs ≠ [] ∧
      qs.Pairwise (fun Q R => ∀ X : Point, Q.Core X → ¬ R.Core X) ∧
      (∀ X : Point, P.Region X ↔ ∃ Q ∈ qs, Q.Region X) ∧
      ∀ Q ∈ qs, ∀ L ∈ ls, ∀ X Y : Point,
        Q.Core X → Q.Core Y → SameSide X Y L := by
  /- Cut by one straight line after another, keeping both pieces of every cell
  (`Arrangement.cut_cells`, from `convex_cut`). -/
  induction ls with
  | nil =>
    refine ⟨[P], List.cons_ne_nil _ _, List.pairwise_singleton _ _, fun X => ⟨fun hX =>
      ⟨P, List.mem_singleton_self P, hX⟩, ?_⟩, fun _ _ L hL => absurd hL List.not_mem_nil⟩
    rintro ⟨Q, hQ, hX⟩
    rw [List.mem_singleton.mp hQ] at hX
    exact hX
  | cons L ls ih =>
    obtain ⟨qs, -, hpw, hcov, hside⟩ := ih
    obtain ⟨A, B, hAB⟩ := Arrangement.opposite_pair P L
    obtain ⟨f, hf⟩ := Arrangement.cut_cells hAB
    /- The pieces make up the cells exactly, so the cell P too. -/
    have hcov' : ∀ X : Point, P.Region X ↔ ∃ R ∈ qs.flatMap f, R.Region X := by
      intro X
      rw [hcov X]
      simp only [List.mem_flatMap]
      constructor
      · rintro ⟨Q, hQ, hX⟩
        obtain ⟨R, hR, hRX⟩ := ((hf Q).1 X).mp hX
        exact ⟨R, ⟨Q, hQ, hR⟩, hRX⟩
      · rintro ⟨R, ⟨Q, hQ, hR⟩, hRX⟩
        exact ⟨Q, hQ, ((hf Q).1 X).mpr ⟨R, hR, hRX⟩⟩
    refine ⟨qs.flatMap f, ?_, ?_, hcov', ?_⟩
    · /- A corner of P is in some piece. -/
      obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil P.corners (by
        intro he
        have hl := P.convex.1
        rw [he] at hl
        simp at hl)
      obtain ⟨R, hR, -⟩ := (hcov' c).mp (Extreme.corner_region P.convex hc)
      exact List.ne_nil_of_mem hR
    · /- Pieces of one cell lie on opposite sides; pieces of different cells, inside cells
      that lie apart. -/
      refine List.pairwise_flatMap.mpr ⟨fun Q _ => (hf Q).2.2.2, ?_⟩
      exact hpw.imp fun {Q₁ Q₂} h₁₂ R hR S hS X hRX hSX =>
        h₁₂ X ((hf Q₁).2.1 R hR X hRX) ((hf Q₂).2.1 S hS X hSX)
    · /- Each piece is on one side of the new line, and within its cell for the others. -/
      intro R hR L' hL' X Y hX hY
      obtain ⟨Q, hQ, hRQ⟩ := List.mem_flatMap.mp hR
      rcases List.mem_cons.mp hL' with rfl | hL'
      · exact (hf Q).2.2.1 R hRQ X Y hX hY
      · exact hside Q hQ L' hL' X Y ((hf Q).2.1 R hRQ X hX) ((hf Q).2.1 R hRQ Y hY)

/-- Inside one open arrangement cell, an outline's parity is constant. -/
theorem outline_cell_constant (F : Outline) (Q : ConvexCell) (ls : List Line)
    (hs : ∀ ps ∈ F.loops, ∀ s ∈ sides ps,
      ∃ L ∈ ls, OnLine s.1 L ∧ OnLine s.2 L)
    (hQ : ∀ L ∈ ls, ∀ X Y : Point,
      Q.Core X → Q.Core Y → SameSide X Y L)
    {X Y : Point} (hX : Q.Core X) (hY : Q.Core Y) :
    F.Inside X ↔ F.Inside Y := by
  /- A point of the cell's inside is off every side line, so off the boundary. Join X and Y
  to a third point Z of the inside, off the straight lines from X and from Y to the corners:
  neither finite straight line meets a side line, and good rays along them cross the same
  sides, so no contour's inside changes from X to Z or from Z to Y. -/
  exact CoverFacts.cell_constant F hs hQ hX hY

/-- Selecting the cells with an interior point in the figure gives its exact
closed region, including hole boundaries, auxiliary cuts and corner contacts. -/
theorem outline_cells_cover (F : Outline) (P : ConvexCell)
    (hP : ∀ X : Point, F.Region X → P.Core X) (ls : List Line)
    (hs : ∀ ps ∈ F.loops, ∀ s ∈ sides ps,
      ∃ L ∈ ls, OnLine s.1 L ∧ OnLine s.2 L)
    (qs : List ConvexCell)
    (hc : ∀ X : Point, P.Region X ↔ ∃ Q ∈ qs, Q.Region X)
    (hl : ∀ Q ∈ qs, ∀ L ∈ ls, ∀ X Y : Point,
      Q.Core X → Q.Core Y → SameSide X Y L) :
    ∃ rs : List ConvexCell, rs ≠ [] ∧ rs.Sublist qs ∧
      (∀ Q : ConvexCell, Q ∈ rs ↔
        Q ∈ qs ∧ ∃ X : Point, Q.Core X ∧ F.Inside X) ∧
      (∀ X : Point, F.Region X ↔ ∃ Q ∈ rs, Q.Region X) := by
  classical
  /- Keep the cells with a point of their inside inside the figure. -/
  obtain ⟨rs, hrs⟩ : ∃ rs : List ConvexCell,
      rs = qs.filter fun Q => decide (∃ X : Point, Q.Core X ∧ F.Inside X) := ⟨_, rfl⟩
  have hmem : ∀ Q : ConvexCell, Q ∈ rs ↔ Q ∈ qs ∧ ∃ X : Point, Q.Core X ∧ F.Inside X := by
    intro Q
    rw [hrs, List.mem_filter, decide_eq_true_eq]
  have hreg : ∀ X : Point, F.Region X ↔ ∃ Q ∈ rs, Q.Region X := by
    intro X
    constructor
    · /- Near X lie only the cells whose closed regions hold X (`clear_of_cells`). Near X there
      is a point Y inside the figure: X itself, or, on the boundary, an end of a short finite
      straight line across a side, near a point of that side at no corner, where exactly one
      contour's inside changes (`region_filled`). Y lies in some cell, which therefore holds
      X; and from Y a point of that cell's inside is inside the figure as Y is
      (`cell_point`). -/
      intro hX
      obtain ⟨hp, hp1, hp2⟩ := CoverFacts.clear_of_cells X qs
      obtain ⟨Y, hY, hYp⟩ := CoverFacts.region_filled F hX hp hp1
      obtain ⟨Q, hQ, hQY⟩ := (hc Y).mp (Tiling.core_region (hP Y (Or.inr hY)))
      obtain ⟨W, hW, hWY⟩ := CoverFacts.cell_point F hs (hl Q hQ) hY.1 hQY
      exact ⟨Q, (hmem Q).mpr ⟨hQ, W, hW, hWY.mpr hY⟩, hp2 Y hYp Q hQ hQY⟩
    · /- A kept cell's inside is inside the figure throughout (`outline_cell_constant`). A
      point of its closed region off the boundary has a point of its inside that is inside the
      figure exactly when it is (`cell_point`), so it is inside the figure too. -/
      rintro ⟨Q, hQ, hQX⟩
      obtain ⟨hQ, Z, hZ, hZi⟩ := (hmem Q).mp hQ
      by_cases hb : F.Boundary X
      · exact Or.inl hb
      · obtain ⟨W, hW, hWX⟩ := CoverFacts.cell_point F hs (hl Q hQ) hb hQX
        exact Or.inr (hWX.mp ((outline_cell_constant F Q ls hs (hl Q hQ) hZ hW).mp hZi))
  refine ⟨rs, ?_, hrs ▸ List.filter_sublist, hmem, hreg⟩
  /- A corner of a contour is in the figure, so in a kept cell. -/
  obtain ⟨ps, hps⟩ := List.exists_mem_of_ne_nil F.loops F.ne
  obtain ⟨V, hV⟩ : ∃ V : Point, V ∈ ps := by
    have hlen := (F.simple ps hps).1
    cases ps with
    | nil => simp at hlen
    | cons V _ => exact ⟨V, List.mem_cons_self⟩
  obtain ⟨Q, hQ, -⟩ := (hreg V).mp (Or.inl ⟨ps, hps, OutlineFacts.vertex_boundary hV⟩)
  exact List.ne_nil_of_mem hQ




end Elements.Figures
