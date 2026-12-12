import Elements
import Elements.BookIII.Cutting

/-!
# Cutting and contact within, with circumference coincidence

The names ending in `today` originally compared the statements at bd3b72a on
19 October 2026. Since 14 November 2026 they instead audit those readings with
"different" meaning non-coinciding circumferences (`¬ SameCircle`), including the
internal contact definition `TouchesInternallyToday`. They no longer claim to recover
inequality of opaque circle objects.

Since the same day III.5, III.6 and III.11 to III.13 are stated with cutting and touching
said at the point (`CirclesCutAt`, `CirclesTouchAt`, `TouchesInternallyAt`,
`TouchesExternallyAt`). The audits below recover the earlier whole-circle readings from
those statements: each earlier hypothesis gives the hypothesis at the point, since what
holds of every point holds of those near the point of contact, and III.13's earlier form,
with one point of contact and one common point, is its companions `Prop13.internally` and
`Prop13.externally`.

`CirclesCut.of_meet` remains in `Elements/BookIII/Cutting.lean`, with its two centres
separated by `Prop6.combined`. The examples below check its migrated type. III.10
closes by the combined III.5/6 directly. `within_point` uses that III.10 to find an
interior point. Nothing here enters the certificate. `lake build Audit` checks the
statements and the axiom pins.
-/

set_option warningAsError true

namespace Audit

open Elements Elements.Tacit Elements.BookIII

/-- The step of the crossing bridge, proved in `Elements/BookIII/Cutting.lean`, has the
migrated statement: difference is non-coincidence of circumferences. -/
example : type_of% @CirclesCut.cut_point =
    ∀ {α β : Circle} {B C : Point}, ¬ SameCircle α β → B ≠ C → OnCircle B α → OnCircle B β →
      OnCircle C α → OnCircle C β → ∃ P : Point, OnCircle P α ∧ InsideCircle P β := rfl

/-- The crossing bridge, proved in `Elements/BookIII/Cutting.lean`, has the
migrated statement, with non-coincidence of circumferences. -/
example : type_of% @CirclesCut.of_meet =
    ∀ {α β : Circle}, ¬ SameCircle α β → CirclesMeet α β →
      CirclesMeet α β ∧ (∃ P : Point, OnCircle P α ∧ InsideCircle P β) ∧
        ∃ P : Point, OnCircle P β ∧ InsideCircle P α := rfl

/-- The crossing bridge with difference read as non-coincidence. -/
example {α β : Circle} (hne : ¬ SameCircle α β) (h : CirclesMeet α β) :
    CirclesMeet α β ∧ (∃ P : Point, OnCircle P α ∧ InsideCircle P β) ∧
      ∃ P : Point, OnCircle P β ∧ InsideCircle P α :=
  CirclesCut.of_meet hne h

/-- For two different circles, if no point of the inner circle is outside
the outer, some point of it is within the outer. Otherwise every point of it would be on
the outer, and three of them would make the circles one (III.10). -/
theorem within_point {α β : Circle} (hne : ¬ SameCircle α β)
    (hnot : ∀ P : Point, OnCircle P β → ¬ OutsideCircle P α) :
    ∃ P : Point, OnCircle P β ∧ InsideCircle P α := by
  refine Classical.byContradiction fun h => ?_
  have on : ∀ P : Point, OnCircle P β → OnCircle P α := fun P hP =>
    Classical.byContradiction fun hPα => hnot P hP ⟨fun hi => h ⟨P, hP, hi⟩, hPα⟩
  obtain ⟨X, hX, -⟩ := exists_point_on_circle β []
  obtain ⟨Y, hY, hYX⟩ := exists_point_on_circle β [X]
  obtain ⟨Z, hZ, hZXY⟩ := exists_point_on_circle β [X, Y]
  have hXY : X ≠ Y := fun e => hYX (e ▸ List.mem_singleton_self X)
  have hXZ : X ≠ Z := fun e => hZXY (e ▸ List.mem_cons_self)
  have hYZ : Y ≠ Z := fun e => hZXY (e ▸ List.mem_cons_of_mem _ (List.mem_singleton_self Y))
  exact hne (Prop10 (on X hX) hX (on Y hY) hY (on Z hZ) hZ hXY hXZ hYZ)

/-- Two different circles ABC and CDG meeting at two distinct points cannot have E
as a common centre. Circles so placed cut one another at each point where they meet
(`Prop13.circlesCut_iff`, through the bridge), and III.5 applies there. -/
example {E : Point} {ABC CDG : Circle} (hne : ¬ SameCircle ABC CDG) (hcut : CirclesMeet ABC CDG) :
    ¬ (Centre E ABC ∧ Centre E CDG) := by
  obtain ⟨B, -, -, hB₁, hB₂, -, -⟩ := id hcut
  exact Prop5 ((Prop13.circlesCut_iff hB₁ hB₂).mp (CirclesCut.of_meet hne hcut))

/-- Two different circles ABC and CDG meeting at two distinct points cannot have E as a
common centre. This recovers the earlier III.5 from III.5 and III.6 taken together
(`Prop6.combined`): the circles are two and have a common point. -/
theorem III_5_today {E : Point} {ABC CDG : Circle} (hne : ¬ SameCircle ABC CDG)
    (hcut : CirclesMeet ABC CDG) : ¬ (Centre E ABC ∧ Centre E CDG) := by
  obtain ⟨B, -, -, hB₁, hB₂, -, -⟩ := hcut
  exact Prop6.combined hne hB₁ hB₂

/-- The earlier contact within: the circles meet, are two, and no point of the inner
circle is outside the outer. -/
def TouchesInternallyToday (α β : Circle) (C : Point) : Prop :=
  OnCircle C α ∧ OnCircle C β ∧ ¬ SameCircle α β ∧ ∀ P : Point, OnCircle P β → ¬ OutsideCircle P α

/-- The earlier contact within gives contact within at the point: what holds of every point
of the inner circle holds of those near C. -/
theorem TouchesInternallyToday.at {α β : Circle} {C : Point}
    (h : TouchesInternallyToday α β C) : TouchesInternallyAt α β C := by
  obtain ⟨γ, hγ⟩ := exists_circle_about C
  exact ⟨h.1, h.2.1, h.2.2.1, γ, hγ, fun P _ => h.2.2.2 P⟩

/-- If ABC and CDE touch at C under the earlier reading, either one within the other or
without, they cannot have F as a common centre. For contact within the circles are
different and no point of the inner is outside the outer; for contact without no point is
within both. Each gives contact at the point, and III.6 applies. -/
theorem III_6_today {C F : Point} {ABC CDE : Circle}
    (htouch : TouchesInternallyToday ABC CDE C ∨ TouchesInternallyToday CDE ABC C ∨
      (OnCircle C ABC ∧ OnCircle C CDE ∧ ∀ P : Point, InsideCircle P ABC → ¬ InsideCircle P CDE)) :
    ¬ (Centre F ABC ∧ Centre F CDE) := by
  rcases htouch with h | h | h
  · exact Prop6 h.at.touch
  · exact Prop6 h.at.touch.symm
  · exact Prop6 (TouchesExternallyAt.of_whole h).touch

/-- Let F and G be the centres of ABC and ADE. If the circles are different, meet at A,
and no point of ADE is outside ABC, then G lies between F and A. This recovers the earlier
III.11 from III.11 stated with contact at the point. F and G remain in the statement
because its conclusion orders them with A. -/
theorem III_11_today {A F G : Point} {ABC ADE : Circle} (hF : Centre F ABC) (hG : Centre G ADE)
    (htouch : TouchesInternallyToday ABC ADE A) : Between F G A :=
  Prop11 hF hG htouch.at

/-- If ABDC and EBFD are different, meet at D, and no point of one is outside the other,
any common point B equals D. If ACK and ABDC meet at A and no point is within both, any
common point C equals A. This is the earlier III.13, which took one point of contact and
one common point; it is recovered from III.13's companions `Prop13.internally` and
`Prop13.externally`. It still implies the earlier form with three supplied centres, since
that form follows by ignoring those extra hypotheses. -/
theorem III_13_today {A B C D : Point} {ABDC EBFD ACK : Circle} :
    ((TouchesInternallyToday ABDC EBFD D ∨ TouchesInternallyToday EBFD ABDC D) →
      OnCircle B ABDC → OnCircle B EBFD → B = D) ∧
    ((OnCircle A ACK ∧ OnCircle A ABDC ∧ ∀ P : Point, InsideCircle P ACK → ¬ InsideCircle P ABDC) →
      OnCircle C ACK → OnCircle C ABDC → C = A) := by
  refine ⟨fun h => Prop13.internally (h.elim (fun h => Or.inl h.at) (fun h => Or.inr h.at)),
    fun h => Prop13.externally (TouchesExternallyAt.of_whole h)⟩

/-- The III.5 audit has the earlier reading with difference now meaning non-coincidence. -/
example : type_of% @III_5_today =
    ∀ {E : Point} {ABC CDG : Circle}, ¬ SameCircle ABC CDG → CirclesMeet ABC CDG →
      ¬ (Centre E ABC ∧ Centre E CDG) := rfl

end Audit

/-! ## What the bridges rest on

These pins are renewed from Lean after the circle migration of 14 November 2026 and the
restatement of cutting and touching at the point on the same day, and again when Metric 1
was taken whole (`len_eq_zero_iff`). The bridges use the
proved combined III.5/6, III.7/8 and III.10; the audits of contact use III.11 to III.13.
No pin contains the removed circle-identity axiom. The statements of the audits read difference
through
`SameCircle`; their names are retained to keep the comparison inspectable.
-/

/--
info: 'Audit.III_5_today' depends on axioms: [propext,
 Classical.choice,
 Elements.Definition15,
 Elements.Postulate1,
 Elements.Postulate2,
 Elements.Postulate3,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.exists_point,
 Elements.Tacit.exists_point_inside_circle,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero]
-/
#guard_msgs in
#print axioms Audit.III_5_today

/--
info: 'Audit.III_6_today' depends on axioms: [propext,
 Classical.choice,
 Elements.Definition15,
 Elements.Postulate1,
 Elements.Postulate2,
 Elements.Postulate3,
 Elements.Postulate4,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.angle_add_of_inside,
 Elements.Tacit.angle_eq_of_same_rays,
 Elements.Tacit.angle_symm,
 Elements.Tacit.area_add_of_between,
 Elements.Tacit.area_eq_zero_of_collinear,
 Elements.Tacit.area_rotate,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.circles_meet,
 Elements.Tacit.circles_meet_same_side,
 Elements.Tacit.exists_centre,
 Elements.Tacit.exists_point,
 Elements.Tacit.exists_point_inside_circle,
 Elements.Tacit.exists_point_on_line,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.line_unique,
 Elements.Tacit.lines_meet_of_opposite_sides,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero,
 Elements.Tacit.not_on_line_of_same_side,
 Elements.Tacit.pasch2,
 Elements.Tacit.same_ray_of_angle_eq_zero,
 Elements.Tacit.same_side_trans,
 Elements.Tacit.superposition]
-/
#guard_msgs in
#print axioms Audit.III_6_today

/--
info: 'Audit.III_11_today' depends on axioms: [propext,
 Classical.choice,
 Elements.Definition15,
 Elements.Postulate1,
 Elements.Postulate2,
 Elements.Postulate3,
 Elements.Postulate4,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.angle_add_of_inside,
 Elements.Tacit.angle_eq_of_same_rays,
 Elements.Tacit.angle_symm,
 Elements.Tacit.area_add_of_between,
 Elements.Tacit.area_eq_zero_of_collinear,
 Elements.Tacit.area_rotate,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.circles_meet,
 Elements.Tacit.circles_meet_same_side,
 Elements.Tacit.exists_centre,
 Elements.Tacit.exists_point,
 Elements.Tacit.exists_point_inside_circle,
 Elements.Tacit.exists_point_on_line,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.line_unique,
 Elements.Tacit.lines_meet_of_opposite_sides,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero,
 Elements.Tacit.not_on_line_of_same_side,
 Elements.Tacit.pasch2,
 Elements.Tacit.same_ray_of_angle_eq_zero,
 Elements.Tacit.same_side_trans,
 Elements.Tacit.superposition]
-/
#guard_msgs in
#print axioms Audit.III_11_today

/--
info: 'Audit.III_13_today' depends on axioms: [propext,
 Classical.choice,
 Elements.Definition15,
 Elements.Postulate1,
 Elements.Postulate2,
 Elements.Postulate3,
 Elements.Postulate4,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.angle_add_of_inside,
 Elements.Tacit.angle_eq_of_same_rays,
 Elements.Tacit.angle_symm,
 Elements.Tacit.area_add_of_between,
 Elements.Tacit.area_eq_zero_of_collinear,
 Elements.Tacit.area_rotate,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.circles_meet,
 Elements.Tacit.circles_meet_same_side,
 Elements.Tacit.exists_centre,
 Elements.Tacit.exists_point,
 Elements.Tacit.exists_point_inside_circle,
 Elements.Tacit.exists_point_on_line,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.line_unique,
 Elements.Tacit.lines_meet_of_opposite_sides,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero,
 Elements.Tacit.not_on_line_of_same_side,
 Elements.Tacit.pasch2,
 Elements.Tacit.same_ray_of_angle_eq_zero,
 Elements.Tacit.same_side_trans,
 Elements.Tacit.superposition]
-/
#guard_msgs in
#print axioms Audit.III_13_today

/--
info: 'Elements.CirclesCut.cut_point' depends on axioms: [propext,
 Classical.choice,
 Elements.Definition15,
 Elements.Postulate1,
 Elements.Postulate2,
 Elements.Postulate3,
 Elements.Postulate4,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.angle_add_of_inside,
 Elements.Tacit.angle_eq_of_same_rays,
 Elements.Tacit.angle_symm,
 Elements.Tacit.area_add_of_between,
 Elements.Tacit.area_eq_zero_of_collinear,
 Elements.Tacit.area_rotate,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.circles_meet,
 Elements.Tacit.circles_meet_same_side,
 Elements.Tacit.exists_centre,
 Elements.Tacit.exists_point,
 Elements.Tacit.exists_point_inside_circle,
 Elements.Tacit.exists_point_on_line,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.line_unique,
 Elements.Tacit.lines_meet_of_opposite_sides,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero,
 Elements.Tacit.not_on_line_of_same_side,
 Elements.Tacit.pasch2,
 Elements.Tacit.same_ray_of_angle_eq_zero,
 Elements.Tacit.same_side_trans,
 Elements.Tacit.superposition]
-/
#guard_msgs in
#print axioms Elements.CirclesCut.cut_point

/--
info: 'Elements.CirclesCut.of_meet' depends on axioms: [propext,
 Classical.choice,
 Elements.Definition15,
 Elements.Postulate1,
 Elements.Postulate2,
 Elements.Postulate3,
 Elements.Postulate4,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.angle_add_of_inside,
 Elements.Tacit.angle_eq_of_same_rays,
 Elements.Tacit.angle_symm,
 Elements.Tacit.area_add_of_between,
 Elements.Tacit.area_eq_zero_of_collinear,
 Elements.Tacit.area_rotate,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.circles_meet,
 Elements.Tacit.circles_meet_same_side,
 Elements.Tacit.exists_centre,
 Elements.Tacit.exists_point,
 Elements.Tacit.exists_point_inside_circle,
 Elements.Tacit.exists_point_on_line,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.line_unique,
 Elements.Tacit.lines_meet_of_opposite_sides,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero,
 Elements.Tacit.not_on_line_of_same_side,
 Elements.Tacit.pasch2,
 Elements.Tacit.same_ray_of_angle_eq_zero,
 Elements.Tacit.same_side_trans,
 Elements.Tacit.superposition]
-/
#guard_msgs in
#print axioms Elements.CirclesCut.of_meet

/--
info: 'Audit.within_point' depends on axioms: [propext,
 Classical.choice,
 Elements.Definition15,
 Elements.Postulate1,
 Elements.Postulate2,
 Elements.Postulate3,
 Elements.Postulate4,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.angle_add_of_inside,
 Elements.Tacit.angle_eq_of_same_rays,
 Elements.Tacit.angle_symm,
 Elements.Tacit.area_add_of_between,
 Elements.Tacit.area_eq_zero_of_collinear,
 Elements.Tacit.area_rotate,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.circles_meet,
 Elements.Tacit.circles_meet_same_side,
 Elements.Tacit.exists_centre,
 Elements.Tacit.exists_point,
 Elements.Tacit.exists_point_inside_circle,
 Elements.Tacit.exists_point_on_line,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.line_unique,
 Elements.Tacit.lines_meet_of_opposite_sides,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero,
 Elements.Tacit.not_on_line_of_same_side,
 Elements.Tacit.pasch2,
 Elements.Tacit.same_ray_of_angle_eq_zero,
 Elements.Tacit.same_side_trans,
 Elements.Tacit.superposition]
-/
#guard_msgs in
#print axioms Audit.within_point

/-! ## What III.5 and III.6 rest on

III.5 and III.6 are stated with cutting and touching at the point. Each is proved by
Euclid's line from the supposed common centre: Definition I.15, Postulates 1 and 3, and the
line, length and order rules, Metric 1 (`len_eq_zero_iff`) among them, by which a radius is
something (`radius_ne_zero`, an assumption until 14 November 2026). The combined theorem
`Prop6.combined` is III.5 and III.6 taken together, proved after III.6 from them.
-/

/--
info: 'Elements.BookIII.Prop5' depends on axioms: [propext,
 Classical.choice,
 Elements.Definition15,
 Elements.Postulate1,
 Elements.Postulate2,
 Elements.Postulate3,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.exists_point,
 Elements.Tacit.exists_point_inside_circle,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero]
-/
#guard_msgs in
#print axioms Elements.BookIII.Prop5

/--
info: 'Elements.BookIII.Prop6' depends on axioms: [propext,
 Classical.choice,
 Elements.Definition15,
 Elements.Postulate1,
 Elements.Postulate2,
 Elements.Postulate3,
 Quot.sound,
 Elements.Tacit.add_assoc,
 Elements.Tacit.add_comm,
 Elements.Tacit.add_lt_add_right,
 Elements.Tacit.add_zero,
 Elements.Tacit.between_cases,
 Elements.Tacit.between_symm,
 Elements.Tacit.exists_point_inside_circle,
 Elements.Tacit.len_add_of_between,
 Elements.Tacit.len_eq_zero_iff,
 Elements.Tacit.len_symm,
 Elements.Tacit.line_circle_between,
 Elements.Tacit.line_leaves_circle,
 Elements.Tacit.lt_irrefl,
 Elements.Tacit.lt_trans,
 Elements.Tacit.lt_trichotomy,
 Elements.Tacit.not_between_of_between,
 Elements.Tacit.not_lt_zero]
-/
#guard_msgs in
#print axioms Elements.BookIII.Prop6
