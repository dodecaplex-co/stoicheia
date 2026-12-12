import Elements.Figure.Basics
import Elements.BookI.Prop03
import Elements.BookI.Prop04

/-!
# Book I, Proposition 6

Euclid's text, in Heath's translation: [`heath/I/06.md`](../../heath/I/06.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

This is the first proof in the *Elements* by *reductio ad absurdum*. Euclid
supposes that AB is the greater and lets the argument fall apart; the case in
which AC is the greater is the same argument with B and C exchanged, so
the Lean makes the argument once, for any triangle with equal angles at the
base, and uses it both ways round.
-/

namespace Elements.BookI

open Tacit

/-- The step Heath points out: because D is between A and B, the
triangle DBC is less than the triangle ACB. It is Book Zero's
`area_lt_of_cut`, the part less than the whole for triangles, read for our
letters: the straight line CD cuts ACB into DBC and ADC, a rule we assume
(System E, Diagram-area 2); ADC is something; and the whole is greater than
the part (C.N. 5). -/
theorem Prop6.less {A B C D : Point} (hABC : Triangle A B C) (hBDA : Between B D A) :
    △ D B C < △ A C B := by
  have := area_lt_of_cut hABC.cba hBDA
  rwa [area_cba C B D, area_rotate C B A] at this

/-- If in a triangle two angles be equal to one another, the sides which subtend the equal angles
will also be equal to one another. -/
theorem Prop6 {A B C : Point} (hABC : Triangle A B C) (h : ∠ A B C = ∠ A C B) :
    ‖A B‖ = ‖A C‖ := by
  -- Let ABC be a triangle having the angle ABC equal to the angle ACB;
  -- I say that the side AB is also equal to the side AC.
  -- For, if AB is unequal to AC, one of them is greater.
  /- That of two unequal lengths one is the greater is a tacit rule of
     magnitude (System E §3.5), `Magnitude.lt_or_gt_of_ne` (`lt_trichotomy`). -/
  /- Euclid takes AB to be the greater. The other case is his argument again
     with B and C exchanged, so we give the argument for every triangle whose
     angles at B and C are equal, and use it twice below. -/
  have greater : ∀ {B C : Point}, Triangle A B C → ∠ A B C = ∠ A C B →
      ‖A C‖ < ‖A B‖ → False := by
    intro B C hABC h hAC_AB
    -- Let AB be greater; and from AB the greater let DB be cut off equal to AC the less;
    /- Heath gives no reference here, but cutting off is I.3, from the end B. -/
    have hAC_BA : ‖A C‖ < ‖B A‖ := by rw [len_symm B A]; exact hAC_AB
    obtain ⟨D, hBDA, hBD⟩ := Prop3 (A := B) (B := A) hABC.ne₁₃ hAC_BA
    -- let DC be joined.
    /- DC is joined by Postulate 1 in `Prop6.less` below, as CD cuts ACB. `hBDC` shows that
       D, B and C are not on one straight line, so that DBC is a triangle for I.4 below. -/
    have hBDC : Triangle B D C := hABC.bac.of_between_left hBDA
    -- Then, since DB is equal to AC,
    have hDB : ‖D B‖ = ‖A C‖ := (len_symm D B).trans hBD
    -- and BC is common,
    have hBC : ‖B C‖ = ‖C B‖ := len_symm B C
    -- the two sides DB, BC are equal to the two sides AC, CB respectively;
    have hsides : ‖B D‖ = ‖C A‖ ∧ ‖B C‖ = ‖C B‖ :=
      ⟨(len_symm B D).trans (hDB.trans (len_symm A C)), hBC⟩
    -- and the angle DBC is equal to the angle ACB;
    /- The angle DBC is the angle ABC itself, since D lies on the ray from B
       through A (`angle_onRay_left` in Book Zero, from System E's Diagram-angle
       4), and ABC is equal to ACB by hypothesis. -/
    have hDBC : ∠ D B C = ∠ A C B :=
      (angle_onRay_left (OnRay.of_between hBDA) hABC.ne₂₃.symm).trans h
    -- therefore the base DC is equal to the base AB,
    /- This is I.4, applied to the triangles DBC and ACB. -/
    obtain ⟨hDC_AB, hBDC_CAB, -, -⟩ :=
      Prop4 hBDC hABC.cab hsides.1 hsides.2 hDBC
    -- and the triangle DBC will be equal to the triangle ACB,
    have hequal : △ D B C = △ A C B :=
      (area_bac D B C).trans (hBDC_CAB.trans (area_bac C A B))
    -- the less to the greater:
    /- Heath: "Euclid assumes that, because D is between A and B, the
       triangle DBC is less than the triangle ABC. Some postulate is necessary
       to justify this tacit assumption" (vol. 1, p. 256). Ours are two rules of
       areas that we assume: that CD cuts the triangle ACB into DBC and ADC
       (System E, Diagram-area 2), and that ADC, a triangle, is something
       (Diagram-area 1); with them the whole triangle is greater than its part
       by Common Notion 5 (`Prop6.less`). -/
    have hless : △ D B C < △ A C B := Prop6.less hABC hBDA
    -- which is absurd.
    rw [hequal] at hless
    exact lt_irrefl _ hless
  -- Therefore AB is not unequal to AC;
  have hnot : ¬ ‖A B‖ ≠ ‖A C‖ := fun hne =>
    (Magnitude.lt_or_gt_of_ne hne).elim (greater hABC.acb h.symm) (greater hABC h)
  -- it is therefore equal to it.
  /- Reductio ad absurdum: a length not unequal to another is equal to it. -/
  exact Classical.byContradiction hnot
  -- Therefore etc.
  -- Q. E. D.

end Elements.BookI
