import Elements.Figure.Basics
import Elements.BookI.Prop04
import Elements.BookI.Prop34
import Elements.BookI.Prop46
import Elements.BookI.Prop47
import Elements.BookI.HelpersParallels
import Elements.BookI.HelpersSquares

/-!
# Book I: the squares on straight lines

I.48 speaks of "the square on DA", "the square on DC" as things a straight line has, without
describing them, and cites I.47 of them: "the square on DC is equal to the squares on DA, AC,
for the angle DAC is right [I. 47]"; then it passes from equal squares to equal sides
without a word: "so that the side DC is also equal to BC". Book II speaks of the squares on
straight lines in the same way: "the square on EA is equal to the squares on AC, CE, for the
angle ACE is right" (II.9, Heath, vol. 1, p. 393). The square on a straight line is `sq`
(`Elements/Foundations/DefinitionsII.lean`), the rectangle contained by a straight line and itself.
So what Euclid takes for granted here is said once, from Book I, before I.48: rectangles contained
by equal straight lines are equal (`Rectangle.congr`), so that a rectangle drawn is the rectangle
named by its sides (`Rectangle.contained`, `Rectangle.eq_rect`); a square drawn is the square on its
side (`Square.eq_sq`, `Square.described`); I.47 is true of the squares on the sides
(`BookI.Prop47.sq`); the square on a straight line is something (`sq_pos`); and equal squares are on
equal straight lines (`BookI.Prop46.sq`).

Each of these cites Book I only. They stood in Book II's and Book III's common files
(`Elements/BookII/Rectangles.lean`, `Elements/BookIII/Squares.lean`), which import this one;
their names and statements are as they were.

The certificate walks through these steps as it walks through any helper, so a proof that uses one
is recorded as citing the propositions inside it; each docstring ends with them. `BookI.Prop47.sq`
is the exception: a companion of I.47, it is an entry in its own right (`Elements/Companions.lean`),
so a proof that uses it is recorded as citing "I.47 sq".
-/

namespace Elements

open Tacit BookI

variable {A B C D E F G H K P Q R S P' Q' R' S' : Point}

/-! ## Rectangles named by their sides -/

/-- Rectangles contained by equal straight lines are equal: if the rectangles PQRS,
P'Q'R'S' have PQ equal to P'Q' and PS to P'S', they are equal. The diameter
QS cuts off the triangle SPQ, right-angled at P, which is half the rectangle
[I. 34]; and the two halves are equal [I. 4]. Euclid takes this for granted whenever
he names a rectangle by its sides. [I. 4, I. 34] -/
theorem Rectangle.congr (h : Rectangle P Q R S) (h' : Rectangle P' Q' R' S')
    (h₁ : ‖P Q‖ = ‖P' Q'‖) (h₂ : ‖P S‖ = ‖P' S'‖) :
    quadArea P Q R S = quadArea P' Q' R' S' := by
  have half : ∀ {P Q R S : Point}, Rectangle P Q R S →
      quadArea P Q R S = △ P S Q + △ P S Q := by
    intro P Q R S h
    have hp : Parallelogram S P Q R := h.1.rotate.rotate.rotate
    rw [hp.quadArea_rotate, Prop34.bisect hp, area_bac S P Q]
  have hp : Parallelogram S P Q R := h.1.rotate.rotate.rotate
  have hp' : Parallelogram S' P' Q' R' := h'.1.rotate.rotate.rotate
  have t : △ P S Q = △ P' S' Q' :=
    (Prop4 hp.triangle.bac hp'.triangle.bac h₂ h₁ (h.2.1.trans h'.2.1.symm)).2.1
  rw [half h, half h', t]

/-- **A rectangle is contained by its sides** (Definition II.1): the rectangle PQRS is
the rectangle contained by PQ, PS, the two straight lines containing its right
angle at P. `rect` chose some rectangle contained by straight lines equal to these,
and by `Rectangle.congr` the two are equal. [I. 4, I. 34] -/
theorem Rectangle.contained (h : Rectangle P Q R S) : quadArea P Q R S = rect P Q P S := by
  have hex : ∃ x, Contain ‖P Q‖ ‖P S‖ x := ⟨_, Or.inr ⟨P, Q, R, S, h, rfl, rfl, rfl⟩⟩
  unfold rect
  rcases Classical.epsilon_spec hex with ⟨h0 | h0, -⟩ | ⟨P', Q', R', S', h', h₁, h₂, hx⟩
  · exact absurd (eq_of_len_eq_zero h0) h.1.1.1
  · exact absurd (eq_of_len_eq_zero h0).symm h.1.2.2.1
  · rw [← hx]
    exact h.congr h' h₁.symm h₂.symm

/-- Euclid's way of naming a rectangle: "BH is the rectangle A, BC, for it is contained
by GB, BC, and BG is equal to A" (II.1). If the sides PQ, PS of the rectangle
PQRS are equal to AB, CD, it is the rectangle contained by AB, CD.
[I. 4, I. 34] -/
theorem Rectangle.eq_rect (h : Rectangle P Q R S) (h₁ : ‖P Q‖ = ‖A B‖) (h₂ : ‖P S‖ = ‖C D‖) :
    quadArea P Q R S = rect A B C D :=
  h.contained.trans (rect_congr h₁ h₂)

/-! ## Squares named by their sides -/

/-- A square is the square on its side: the square ABCD, a parallelogram, is the
square on AB. [I. 4, I. 34] -/
theorem Square.eq_sq (h : Square A B C D) (hp : Parallelogram A B C D) :
    quadArea A B C D = sq A B :=
  (h.rectangle hp).eq_rect rfl h.len_eq

/-- The square ADEB that I.46 describes on AB is a parallelogram [I. 28], and it is
the square on AB: "AE is the square on AB" (II.2). [I. 4, I. 28, I. 34] -/
theorem Square.described (h : Square A D E B) :
    Parallelogram A D E B ∧ quadArea A D E B = sq A B := by
  have hp : Parallelogram A D E B :=
    (Prop28.square h.rotate.rotate.rotate).rotate
  exact ⟨hp, (h.eq_sq hp).trans (sq_congr h.len_eq.symm)⟩

/-! ## I.47 and I.46, said of the squares on straight lines -/

/-- **I.47 for the squares on straight lines.** In the triangle ABC right-angled at
A, the square on BC is equal to the squares on BA, AC. Book II cites I.47 in
this form: "the square on EA is equal to the squares on AC, CE, for the angle ACE is
right" (II.9). The three squares are described outward [I. 46], I.47 compares them,
and each is the square on its side (`Square.described`).
[I. 4, I. 28, I. 34, I. 46, I. 47] -/
theorem BookI.Prop47.sq (hABC : Triangle A B C) (hright : ∠ B A C = ∟) :
    sq B C = sq B A + sq A C := by
  /- The square on BC is described on the other side of BC from A. -/
  obtain ⟨P, hP, -⟩ := exists_oppositeSidesOf hABC.bca []
  obtain ⟨D, E, hBDEC, hD, hE⟩ := Prop46 hABC.ne₂₃ hP.triangle
  /- The square on AB is described on the other side of AB from C. -/
  obtain ⟨Q, hQ, -⟩ := exists_oppositeSidesOf hABC []
  obtain ⟨G, F, hAGFB, hG, hF⟩ := Prop46 hABC.ne₁₂ hQ.triangle
  /- The square on AC is described on the other side of AC from B. -/
  obtain ⟨R, hR, -⟩ := exists_oppositeSidesOf hABC.acb []
  obtain ⟨H, K, hAHKC, hH, hK⟩ := Prop46 hABC.ne₁₃ hR.triangle
  obtain ⟨-, hsq₁⟩ := Square.described hBDEC
  obtain ⟨hp₂, hsq₂⟩ := Square.described hAGFB
  obtain ⟨hp₃, hsq₃⟩ := Square.described hAHKC
  have h47 := Prop47 hABC hright hBDEC (hAGFB.reverse hp₂) (hAHKC.reverse hp₃)
  rw [quadArea_reverse A G F B, quadArea_reverse A H K C, hsq₁, hsq₂, hsq₃] at h47
  rw [h47, sq_symm A B]

/-- The square on a straight line is something. Described on AB [I. 46], it is a
parallelogram (`Square.described`), and its diameter cuts it into two triangles, each of
which is something. [I. 4, I. 28, I. 34, I. 46] -/
theorem sq_pos {A B : Point} (hAB : A ≠ B) : 0 < sq A B := by
  obtain ⟨P, hP, -⟩ := exists_off_line hAB []
  obtain ⟨D, E, hsq, -, -⟩ := Prop46 hAB hP
  obtain ⟨hp, heq⟩ := Square.described hsq
  rw [← heq]
  have h₁ : 0 < △ A D E := hp.triangle.area_pos
  have h₂ : 0 < △ A E B := by
    rw [← area_rotate E B A]
    exact hp.rotate.rotate.triangle.area_pos
  exact lt_trans h₁ (CommonNotion5 h₂)

/-- **Equal squares are on equal straight lines.** If the square on AB is equal to the
square on CD, then AB is equal to CD. Each square is described [I. 46] and is the square on
its side (`Square.described`); then I.46's corollary for drawn squares, `Prop46.side_eq`,
compares them. If one of the straight lines is nothing, so is its square, and so the other
(`sq_pos`). [I. 3, I. 4, I. 11, I. 28, I. 29, I. 30, I. 31, I. 34, I. 46] -/
theorem BookI.Prop46.sq {A B C D : Point} (h : sq A B = sq C D) : ‖A B‖ = ‖C D‖ := by
  by_cases hAB : A = B
  · subst hAB
    by_cases hCD : C = D
    · subst hCD
      rw [len_self, len_self]
    · rw [sq_self] at h
      exact absurd h.symm (Magnitude.ne_of_lt (sq_pos hCD)).symm
  · by_cases hCD : C = D
    · subst hCD
      rw [sq_self] at h
      exact absurd h (Magnitude.ne_of_lt (sq_pos hAB)).symm
    /- We describe the squares on AB and on CD [I. 46], each read from the second end of its base, B and D. -/
    obtain ⟨P, hP, -⟩ := exists_off_line hAB []
    obtain ⟨D', E', hsq, -, -⟩ := Prop46 hAB hP
    obtain ⟨hp, heq⟩ := Square.described hsq
    obtain ⟨Q, hQ, -⟩ := exists_off_line hCD []
    obtain ⟨G, H, hsq', -, -⟩ := Prop46 hCD hQ
    obtain ⟨hp', heq'⟩ := Square.described hsq'
    have e₁ : quadArea B A D' E' = Elements.sq A B := by
      rw [← heq, quadArea_rotate₂ D' E' B A, hp.quadArea_rotate]
    have e₂ : quadArea D C G H = Elements.sq C D := by
      rw [← heq', quadArea_rotate₂ G H D C, hp'.quadArea_rotate]
    have := Prop46.side_eq hsq.rotate.rotate.rotate hsq'.rotate.rotate.rotate
      (by rw [e₁, e₂, h])
    rw [len_symm A B, len_symm C D]
    exact this
end Elements
