import Elements.Figure.Convex.Facts

/-!
# Book Zero: a triangle with its sides

One step of brief 0013's route (section 8, row A2 of its ledger). A closed triangle
is the three closed sides of its sides' straight lines, towards the opposite corners
(`closed_triangle_sides`, A2). No proof of the route cites A4, a triangle cut in two from a
corner: the convex cut takes a crossing at an end of a side as a corner, and measures with the
library's `area_cut` (brief 0013, section 8, "The routes taken", C1).

The half-plane arguments follow the probe of 19 October (brief 0013, section 8). Nothing in
Book Zero cites a proposition of the *Elements*.
-/

namespace Elements.Figures

open Tacit

/-- **A closed triangle is three closed sides**: a point is within or on the triangle ABC
exactly when it is on the closed side of each side's straight line towards the opposite
corner. -/
theorem closed_triangle_sides {A B C X : Point} (h : Triangle A B C) :
    OnOrInsideTriangle X A B C ↔
      ClosedSide X A B C ∧ ClosedSide X B C A ∧ ClosedSide X C A B := by
  obtain ⟨L, hAL, hBL⟩ := Postulate1 A B h.ne₁₂
  obtain ⟨M, hBM, hCM⟩ := Postulate1 B C h.ne₂₃
  obtain ⟨N, hCN, hAN⟩ := Postulate1 C A h.ne₁₃.symm
  rw [closedSide_iff_half h.ne₂₃ hBM hCM, closedSide_iff_half h.ne₁₃.symm hCN hAN,
    closedSide_iff_half h.ne₁₂ hAL hBL]
  exact (triangle_halfplanes h hAL hBL hBM hCM hCN hAN).trans
    ⟨fun ⟨hL, hM, hN⟩ => ⟨hM, hN, hL⟩, fun ⟨hM, hN, hL⟩ => ⟨hL, hM, hN⟩⟩



end Elements.Figures
