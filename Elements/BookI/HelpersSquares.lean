import Elements.Figure.Basics
import Elements.BookI.Prop03
import Elements.BookI.Prop04
import Elements.BookI.Prop34
import Elements.BookI.Prop46

/-!
# Book I: square corollaries after I.46

This file holds `Square.parallelogram_of_prop46`, `Prop46.square_eq`, and `Prop46.side_eq`,
separated from `Prop46.lean` for I.47, I.48 and `Squares.lean`, and two more facts of a square
that cite I.46, `Prop46.outward_square` and `Square.quadArea_rotate`. It uses neither of Book II's
definitions `sq` and `rect`, though it imports `Elements/Foundations/DefinitionsII.lean`, which
holds them, through `Elements/Figure/Basics.lean` and `Elements/Figure/Rectangles.lean`. Its
bracketed lists count I.46's construction as I.46, which rests on I.11, I.29, I.30, I.31 and I.34.
-/

namespace Elements

open Tacit

/-- The parallelogram of I.46, for a square already given on a base and side.
Construct I.46's square on BA, toward C. At B and A its right angles put its corners on the rays
BC and AD; its equal sides identify them with C and D. Thus the given square inherits the
parallels drawn in I.46, without I.28. This lemma lives here because its construction uses Book I.
`Prop28.square` (HelpersParallels.lean) states the same fact. Both are kept: `Prop46.square_eq`
and `Prop46.side_eq` below use this one, which identifies a square with the one I.46 constructs
on its base, so that I.47 cites I.46 there, as Heath's reference does, and not I.28;
`Square.described` uses that one, and through it the companions `Prop47.sq` and `Prop48.sq`. -/
theorem Square.parallelogram_of_prop46 {A B C D : Point} (h : Square A B C D) :
    Parallelogram A B C D := by
  have hCD : SameSideOf C D A B := (Square.iff_figure.mp h).2.1
  obtain ⟨X, Y, hs, hp, hX, hY⟩ :=
    BookI.Prop46.construction hCD.1.symm hCD.swap.triangle
  have hXC : X = C :=
    (onRay_of_angle_eq hX (hs.2.2.2.1.trans h.2.2.2.2.1.symm)).eq_of_len_eq
      (hs.len_eq.symm.trans ((len_symm B A).trans h.1))
  have hYD : SameSideOf Y D A B := hY.swap.trans hCD
  have hAYD : ∠ B A Y = ∠ B A D := by
    rw [angle_symm hCD.1.symm hYD.triangle.ne₁₃.symm, hs.2.2.2.2.2.2.1,
      angle_symm hCD.1.symm hYD.symm.triangle.ne₁₃.symm, h.2.2.2.1]
  have hYD_eq : Y = D :=
    (onRay_of_angle_eq hYD hAYD).eq_of_len_eq
      ((len_symm A Y).trans (hs.2.2.1.trans h.len_eq.symm))
  exact hXC ▸ hYD_eq ▸ hp.rotate.rotate.rotate

end Elements

namespace Elements.BookI

open Tacit

/-- Squares described on equal straight lines are equal. Euclid assumes this in
I.48 ("since DA is equal to AB, the square on DA is also equal to the square on
AB"). Heath reports, under I.46, that Proclus proves it. Each square is a
parallelogram (`Square.parallelogram_of_prop46`), so the diameter AC cuts it into the triangles
ABC and ACD, right-angled at B and D; and I.4 makes these equal to the triangles
A'B'C' and A'C'D'. Here a square ABCD is "described on AB" when its far corners
C, D lie on one side of AB, as Definition 22's square has them (`Square.iff_figure`).
[I. 4, I. 46] -/
theorem Prop46.square_eq {A B C D A' B' C' D' : Point} (h : Square A B C D)
    (h' : Square A' B' C' D') (hAB : ‖A B‖ = ‖A' B'‖) :
    quadArea A B C D = quadArea A' B' C' D' := by
  have hp := h.parallelogram_of_prop46
  have hp' := h'.parallelogram_of_prop46
  obtain ⟨⟨h₁, h₂, h₃, -, hB, -, hD⟩, -⟩ := Square.iff_figure.mp h
  obtain ⟨⟨h₁', h₂', h₃', -, hB', -, hD'⟩, -⟩ := Square.iff_figure.mp h'
  /- All four sides of each square are equal to its side AB. -/
  have hBC : ‖B C‖ = ‖B' C'‖ := h₁.symm.trans (hAB.trans h₁')
  have hCD₁ : ‖D C‖ = ‖D' C'‖ := by
    rw [len_symm D C, len_symm D' C', ← h₂, ← h₂']
    exact hBC
  have hDA : ‖D A‖ = ‖D' A'‖ := by
    rw [← h₃, ← h₃']
    exact (len_symm D C).symm.trans (hCD₁.trans (len_symm D' C'))
  have t₁ : △ B A C = △ B' A' C' :=
    (Prop4 hp.triangle.bac hp'.triangle.bac
      ((len_symm B A).trans (hAB.trans (len_symm A' B'))) hBC (hB.trans hB'.symm)).2.1
  have t₂ : △ D C A = △ D' C' A' :=
    (Prop4 hp.rotate.rotate.triangle.bac hp'.rotate.rotate.triangle.bac hCD₁ hDA
      (hD.trans hD'.symm)).2.1
  unfold quadArea
  rw [area_bac A B C, t₁, area_cba A C D, t₂, ← area_bac A' B' C', ← area_cba A' C' D']

/-- Conversely, equal squares are described on equal straight lines. Euclid assumes
this too in I.48 ("therefore the square on DC is equal to the square on BC, so that
the side DC is also equal to BC"). Heath reports, under I.46, Proclus' proof
(vol. 1, pp. 348–349), which places the two squares corner to corner, with a side
of each in one straight line, and reasons from equal triangles to parallels, to a
parallelogram and to equal sides; Heath names no propositions, and we read the
steps as I.39, I.27, I.34 and I.26. We take another road. No rule of ours carries
a square to a new place (`Prop44.place` meets the same limit), so on Proclus' road
too one square would have to be described afresh; we describe it inside the
other, where it is a part of it. Were AB less than
A'B', cut off from A'B' a straight line A'X equal to AB [I. 3], and describe on
it a square A'ZYX on the side of C' [I. 46]. It is equal to the square ABCD (`Prop46.square_eq`); Z
falls on A'D', short of D'; and each square is double the triangle its diameter
cuts off from A' [I. 34]. But the triangle XA'Z is a part of the triangle
B'A'D', and so less. [I. 3, I. 4, I. 34, I. 46] -/
theorem Prop46.side_eq {A B C D A' B' C' D' : Point} (h : Square A B C D)
    (h' : Square A' B' C' D') (hsq : quadArea A B C D = quadArea A' B' C' D') :
    ‖A B‖ = ‖A' B'‖ := by
  /- Each square's far corners lie on one side of its base (`Square.iff_figure`). -/
  have hCD : SameSideOf C D A B := (Square.iff_figure.mp h).2.1
  have hCD' : SameSideOf C' D' A' B' := (Square.iff_figure.mp h').2.1
  /- The square on the less straight line is the less. -/
  have less : ∀ {A B C D A' B' C' D' : Point}, Square A B C D → SameSideOf C D A B →
      Square A' B' C' D' → SameSideOf C' D' A' B' → ‖A B‖ < ‖A' B'‖ →
      quadArea A B C D < quadArea A' B' C' D' := by
    intro A B C D A' B' C' D' h hCD h' hCD' hlt
    have hp' : Parallelogram A' B' C' D' := h'.parallelogram_of_prop46
    have hA'B' : A' ≠ B' := hCD'.1
    obtain ⟨L, hA'_L, hB'_L⟩ := Postulate1 A' B' hA'B'
    /- Cut off A'X equal to AB, and describe the square A'ZYX on it. -/
    obtain ⟨X, hA'XB', hA'X⟩ := Prop3 hCD.1 hlt
    have hX_L : OnLine X L := on_line_of_between_ends hA'XB' hA'_L hB'_L
    have hA'X_ne : A' ≠ X := ne_of_between hA'XB'
    have hC'_L : ¬ OnLine C' L := not_on_line_of_same_side (hCD'.sameSide hA'_L hB'_L)
    obtain ⟨Z, Y, hsqZ, hZ, -⟩ :=
      Prop46 hA'X_ne fun ⟨K, hA'_K, hX_K, hC'_K⟩ =>
        hC'_L ((line_unique hA'X_ne hA'_K hX_K hA'_L hX_L) ▸ hC'_K)
    have hsq' : Square X A' Z Y := hsqZ.rotate.rotate.rotate
    have hps : Parallelogram X A' Z Y := hsq'.parallelogram_of_prop46
    have heq : quadArea A B C D = quadArea X A' Z Y :=
      Prop46.square_eq h hsq' (hA'X.symm.trans (len_symm A' X))
    /- Z falls on A'D', short of D'. -/
    have hZD' : SameSideOf Z D' A' B' :=
      (SameSideOf.of_line hA'B' hA'_L hB'_L (hZ.sameSide hA'_L hX_L)).trans hCD'
    have hZray : OnRay Z A' D' := by
      refine onRay_of_angle_eq hZD' ?_
      rw [angle_onRay_left (OnRay.of_beyond hA'XB') hZD'.triangle.ne₁₃.symm, hsqZ.2.2.2.1,
        angle_symm hA'B'.symm hCD'.symm.triangle.ne₁₃.symm, h'.2.2.2.1]
    have hA'Z : ‖A' Z‖ < ‖A' D'‖ := by
      rw [hsqZ.1.trans (hsqZ.2.1.trans hsqZ.2.2.1), len_symm X A', hA'X, len_symm A' D',
        ← h'.2.2.1, ← h'.2.1, ← h'.1]
      exact hlt
    have hA'ZD' : Between A' Z D' :=
      hZray.between_of_len_lt (OnRay.self hCD'.symm.triangle.ne₁₃) hA'Z
    /- Each square is double the triangle its diameter cuts off from A'. -/
    have hbig : quadArea A' B' C' D' = △ B' A' D' + △ B' A' D' := by
      rw [← hp'.quadArea_rotate, ← quadArea_reverse B' C' D' A']
      exact Prop34.bisect hp'.reverse.rotate.rotate.rotate
    /- And the triangle XA'Z is a part of the triangle B'A'D'. -/
    have hpart : △ X A' Z < △ B' A' D' := by
      rw [area_cba X A' Z]
      refine lt_trans (area_lt_of_cut hZD'.triangle.cab hA'XB') ?_
      rw [area_cba Z A' B']
      exact area_lt_of_cut hCD'.symm.triangle.bac hA'ZD'
    rw [heq, Prop34.bisect hps, hbig]
    exact Magnitude.add_self_lt_add_self hpart
  rcases lt_trichotomy ‖A B‖ ‖A' B'‖ with hlt | heq | hgt
  · exact absurd hsq (Magnitude.ne_of_lt (less h hCD h' hCD' hlt))
  · exact heq
  · exact absurd hsq.symm (Magnitude.ne_of_lt (less h' hCD' h hCD hgt))

/-- Describe a square on the side AB of a triangle ABC, standing on the opposite side
of AB from C, keeping its parallelogram from `Prop46.construction`. [I. 46] -/
theorem Prop46.outward_square {A B C : Point} (hABC : Triangle A B C) :
    ∃ D E : Point, Square A D E B ∧ Parallelogram A D E B ∧
      OppositeSidesOf D C A B ∧ OppositeSidesOf E C A B := by
  obtain ⟨X, hXC, _⟩ := exists_oppositeSidesOf hABC []
  obtain ⟨D, E, hs, hp, hD, hE⟩ := Prop46.construction hABC.ne₁₂ hXC.triangle
  exact ⟨D, E, hs, hp, hD.trans_opposite hXC, hE.trans_opposite hXC⟩

end Elements.BookI

namespace Elements

/-- A square has the same area measured from its next corner. [I. 46] -/
theorem Square.quadArea_rotate {A B C D : Point} (h : Square A B C D) :
    quadArea B C D A = quadArea A B C D :=
  h.parallelogram_of_prop46.quadArea_rotate

end Elements
