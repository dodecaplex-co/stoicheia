import Elements.Foundations.Tacit.Diagram

/-!
# Tacit rules: lengths, angles and areas

Facts about magnitudes that Euclid treats as clear from the definitions: the
straight line AB is the straight line BA, the angle ABC is the angle
CBA. System E, §3.5 (Avigad, Dean and Mumma, 2009).

The following former assumptions are proved in Book Zero:
* `Elements.Figure.RuleBase`: `eq_of_len_eq_zero`, `radius_ne_zero`, `area_degenerate`.
* `Elements.Figure.AreaRules`: `area_swap`.

System E's Metric 9, that triangles equal in all their sides and angles are equal in
area, is not among these rules. The one equality of areas assumed for a triangle moved
is the placement's: a triangle laid down keeps its area (`Tacit.superposition`).

Metric 1 is assumed whole, as System E states it: a length is nothing exactly when its two
ends are one point (`len_eq_zero_iff`). Its first half, `len_self`, is read off it here.
That a circle's radius is not nothing (`radius_ne_zero`), once a rule of our own, is
proved from it in Book Zero (`Elements.Figure.RuleBase`).
-/

namespace Elements.Tacit

variable {A B C D E F : Point}

/-- A length is nothing exactly when its two ends are one point: the "straight line" from a
point to itself has no length, and two different points are some distance apart. (Metric 1) -/
axiom len_eq_zero_iff (A B : Point) : ‖A B‖ = 0 ↔ A = B

/-- The "straight line" from a point to itself has no length. (Metric 1, its first half) -/
theorem len_self (A : Point) : ‖A A‖ = 0 := (len_eq_zero_iff A A).2 rfl

/-- The straight line AB is the straight line BA. (Metric 3) -/
axiom len_symm (A B : Point) : ‖A B‖ = ‖B A‖

/-- The angle ABC is the angle CBA. (Metric 4) -/
axiom angle_symm (hAB : A ≠ B) (hCB : C ≠ B) : ∠ A B C = ∠ C B A

/-- The triangle ABC is the triangle CAB. (Metric 8) -/
axiom area_rotate (A B C : Point) : △ A B C = △ C A B

end Elements.Tacit
