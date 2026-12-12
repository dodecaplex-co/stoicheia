import Elements.Foundations.Postulates

/-!
# Tacit rules: picking points, and where straight lines and circles cross

Euclid often says "let a point be taken at random", or "from the point C, in
which the circles cut one another", without ever saying why such a point
exists. These rules supply the reasons. They are the construction rules of
System E, §3.3 (Avigad, Dean and Mumma, 2009). Postulates 1, 2 and 3 are the
"lines and circles" rules and Points rule 4, and they live in `Postulates.lean`.
One rule here is ours, not System E's: that every circle has a centre
(`exists_centre`), whose content is Euclid's Definitions I.15 and I.16.
Points rule 9 is proved after III.2 in `Elements.BookIII.Prop02`.

The optional list `avoid` lets a new point be chosen different from any points
already in the figure, as System E's "[distinct from …]" clauses do.

Our reading of these rules owes a great deal to LeanEuclid (Logan Murphy,
Kaiyu Yang, Jialiang Sun, Zhaoyu Li, Anima Anandkumar and Xujie Si, 2024),
whose careful Lean rendering of System E we kept open beside the paper the
whole time. Thank you!

The following former assumptions are proved in Book Zero:
* `Elements.Figure.RuleBase`: `exists_point_same_side`.
* `Elements.Figure.Incidence`: `circles_meet_opposite_side`, `exists_point_between`,
  `exists_point_opposite_side`, `exists_point_on_line_off_line`.
* `Elements.Figure.CirclePoints`: `exists_point_on_circle`.
-/

namespace Elements.Tacit

/-! ## Points (System E §3.3) -/

/-- Let a point be taken. (Points 1) -/
axiom exists_point (avoid : List Point) : ∃ A : Point, A ∉ avoid

/-- Let a point be taken on the straight line L. (Points 2) -/
axiom exists_point_on_line (L : Line) (avoid : List Point) :
    ∃ A : Point, OnLine A L ∧ A ∉ avoid

/-- Let a point be taken inside the circle α. (Points 8) -/
axiom exists_point_inside_circle (α : Circle) (avoid : List Point) :
    ∃ A : Point, InsideCircle A α ∧ A ∉ avoid

/-! ## The centre of a circle (ours)

Euclid's definitions give every circle a centre: in a circle "all the straight lines
falling upon it from one point among those lying within the figure are equal to one
another" (Definition I.15), "And the point is called the centre of the circle" (Definition
I.16). System E lets a circle be given without its centre, and reads III.1 as finding one
(Avigad, Dean and Mumma, 2009, §4.2), so this rule is ours. It says that a centre exists,
and no more: that there is only one is `centre_unique`, Generalities 2, proved in
`Elements.Figure.Circles`, and III.1 finds it by Euclid's construction. -/

/-- Every circle has a centre. A rule of our own, not one of System E's: its content is
Euclid's Definitions I.15 and I.16. -/
axiom exists_centre (α : Circle) : ∃ O : Point, Centre O α

/-! ## Intersections (System E §3.3)

Rules 1, 2, 3, 6 and 7 ("let A be the intersection of …") are immediate from
the meanings of `LinesMeet`, `LineMeetsCircle` and `CirclesMeet`, so only the
rules that say *where* the crossing point lies need stating. Intersections 5 is not stated
here: a weaker rule, that a straight line going on beyond a point within a circle passes
out of it, is, and Intersections 5 is proved from it with Postulate 2 and Intersections 4
(`line_circle_beyond`, in `Tacit/Transfer.lean`). -/

/-- A straight line through a point B inside a circle, heading out to a point
C outside it, cuts the circle between B and C. (Intersections 4) -/
axiom line_circle_between {B C : Point} {L : Line} {α : Circle}
    (hB : InsideCircle B α) (hBL : OnLine B L) (hC : OutsideCircle C α) (hCL : OnLine C L) :
    ∃ A : Point, OnCircle A α ∧ OnLine A L ∧ Between B A C

/-- A straight line that goes on beyond a point B within a circle passes out of the circle: if
the straight line from C through B has a point A beyond B, it has a point D beyond B that is not
within the circle. The rule gives that point D. It does not produce the straight line: A must be
given first (Postulate 2 gives it), and A may itself lie within the circle. Nor does it give the
crossing (Intersections 4 gives that). With them it yields Intersections 5 (`line_circle_beyond`,
proved in `Tacit/Transfer.lean`). -/
axiom line_leaves_circle {A B C : Point} {L : Line} {α : Circle}
    (hB : InsideCircle B α) (hBL : OnLine B L) (hCL : OnLine C L) (hAL : OnLine A L)
    (h : Between C B A) : ∃ D : Point, OnLine D L ∧ Between C B D ∧ ¬ InsideCircle D α

/-- Two circles that cut one another do so on each side of the straight line
through their centres. (Intersections 8) -/
axiom circles_meet_same_side {α β : Circle} {B C D : Point} {L : Line}
    (h : CirclesMeet α β) (hC : Centre C α) (hD : Centre D β) (hCL : OnLine C L)
    (hDL : OnLine D L) (hB : ¬ OnLine B L) :
    ∃ A : Point, OnCircle A α ∧ OnCircle A β ∧ SameSide A B L

end Elements.Tacit
