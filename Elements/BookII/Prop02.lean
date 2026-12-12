import Elements.Figure.Basics
import Elements.BookII.Rectangles
import Elements.BookI.Prop04
import Elements.BookI.Prop28
import Elements.BookI.Prop29
import Elements.BookI.Prop30
import Elements.BookI.Prop31
import Elements.BookI.Prop34
import Elements.BookI.Prop46
import Elements.BookI.HelpersParallels

/-!
# Book II, Proposition 2

Euclid's text, in Heath's translation: [`heath/II/02.md`](../../heath/II/02.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.
-/

namespace Elements.BookII

open Tacit

/-- If a straight line be cut at random, the rectangle contained by the whole and both of the
segments is equal to the square on the whole. -/
theorem Prop2 {A B C : Point} (hACB : Between A C B) :
    rect A B B C + rect B A A C = sq A B := by
  -- For let the straight line AB be cut at random at the point C;
  have hAB : A ≠ B := ne_of_between_ends hACB
  -- I say that the rectangle contained by AB, BC together with the rectangle contained by BA,
  -- AC is equal to the square on AB.
  show rect A B B C + rect B A A C = sq A B
  -- For let the square ADEB be described on AB [I. 46], and let CF be drawn through C parallel
  -- to either AD or BE. [I. 31]
  /- The square is a rectangle; CF, parallel to AD, cuts it into the rectangles AF
     and CE (`Rectangle.cut`: I.31, I.30, I.34, and I.13, I.29 for their right angles). -/
  obtain ⟨D, E, hsq, hp, hADEB⟩ := Square.on hAB
  obtain ⟨F, -, -, hACFD, hCBEF, hparts⟩ := (hsq.rectangle hp).reverse.cut hACB
  -- Then AE is equal to AF, CE.
  have hwhole : quadArea A D E B = quadArea A C F D + quadArea C B E F :=
    (quadArea_reverse A D E B).symm.trans hparts
  -- Now AE is the square on AB;
  have hAE : quadArea A D E B = sq A B := hADEB
  -- AF is the rectangle contained by BA, AC, for it is contained by DA, AC, and AD is equal to
  -- AB;
  have hAD : ‖A D‖ = ‖A B‖ := hsq.len_eq.symm
  have hAF : quadArea A C F D = rect B A A C :=
    (hACFD.eq_rect rfl (hAD.trans (len_symm A B))).trans (rect_comm _ _ _ _)
  -- and CE is the rectangle AB, BC, for BE is equal to AB.
  have hBE : ‖B E‖ = ‖A B‖ := (len_symm B E).trans (hsq.2.2.1.trans (len_symm B A))
  have hCE : quadArea C B E F = rect A B B C :=
    hCBEF.1.quadArea_rotate.symm.trans (hCBEF.rotate.eq_rect hBE rfl)
  -- Therefore the rectangle BA, AC together with the rectangle AB, BC is equal to the square
  -- on AB.
  have : rect B A A C + rect A B B C = sq A B := by
    rw [← hAE, hwhole, hAF, hCE]
  -- Therefore etc.
  exact (add_comm _ _).trans this
  -- Q. E. D.

end Elements.BookII
