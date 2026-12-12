import Elements.Figure.Convex.Facts
import Elements.Figure.Convex.AreaHelpers

/-!
# Book Zero: the fan of a convex outline has one sum, from any corner

Step B4 of brief 0013's route (section 8). Successive diagonal changes preserve the fan sum
when its first corner changes (`fan_sum_rotate`), and reversing the corner order preserves it
too (`fan_sum_reverse`). These results compare vertex fans of strictly convex outlines; the
words are in `Foundations/Figures.lean`, and the fan sum of a cell is its area
(`ConvexCell.area`).

Nothing in Book Zero cites a proposition of the *Elements*.
-/

namespace Elements.Figures

open Tacit

/-- Reading the convex outline from its next corner preserves the fan sum. -/
theorem fan_sum_rotate {C' : Point} {cs : List Point} (h : ConvexOutline (C' :: cs)) :
    fanSum (cs ++ [C']) = fanSum (C' :: cs) := by
  cases cs with
  | nil => exact False.elim (by simpa using h.1)
  | cons B cs =>
    cases cs with
    | nil => exact False.elim (by simpa using h.1)
    | cons C ps =>
      change fanSum (B :: ((C :: ps) ++ [C'])) = fanSum (C' :: B :: C :: ps)
      rw [fan_sum_cons, fan_sum_cons]
      exact (fan_area_rotate C' B C ps h.fan_cross).symm

/-- Read the other way round, the fan's sum is the same. -/
theorem fan_sum_reverse {cs : List Point} (h : ConvexOutline cs) :
    fanSum cs.reverse = fanSum cs := by
  cases hr : cs.reverse with
  | nil =>
    have he : cs = [] := List.reverse_eq_nil_iff.mp hr
    subst cs
    exact False.elim (by simpa using h.1)
  | cons A ps =>
    have he : cs = ps.reverse ++ [A] := by
      have he := congrArg List.reverse hr
      simpa using he
    have hc : ConvexOutline (A :: ps.reverse) :=
      (convexOutline_rotate_iff A ps.reverse).mp (he ▸ h)
    rw [he, fan_sum_rotate hc, fan_sum_cons, fan_sum_cons, fan_area_reverse]

end Elements.Figures
