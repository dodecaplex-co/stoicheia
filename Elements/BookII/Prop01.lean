import Elements.Figure.Basics
import Elements.BookII.Rectangles
import Elements.BookI.Prop02
import Elements.BookI.Prop03
import Elements.BookI.Prop04
import Elements.BookI.Prop11
import Elements.BookI.Prop13
import Elements.BookI.Prop29
import Elements.BookI.Prop30
import Elements.BookI.Prop31
import Elements.BookI.Prop34
import Elements.BookI.HelpersParallels

/-!
# Book II, Proposition 1

Euclid's text, in Heath's translation: [`heath/II/01.md`](../../heath/II/01.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

`Prop1` is Euclid's worked configuration: BC cut at the two points D, E into three
segments. His enunciation says "any number of segments whatever", and so do the companions
after it: `Prop1.two` is one cut, by II.1's own construction, and `Prop1.general` any
number, by repeating it, one segment at a time.
-/

namespace Elements.BookII

open Tacit

/-- If there be two straight lines, and one of them be cut into any number of segments whatever, the
rectangle contained by the two straight lines is equal to the rectangles contained by the uncut
straight line and each of the segments. -/
theorem Prop1 {A₁ A₂ B C D E : Point} (hA : A₁ ≠ A₂) (hBDE : Between B D E) (hDEC : Between D E C) :
    rect A₁ A₂ B C = rect A₁ A₂ B D + rect A₁ A₂ D E + rect A₁ A₂ E C := by
  -- Let A, BC be two straight lines, and let BC be cut at random at the points D, E;
  have hBDC : Between B D C := between_of_between_right hBDE hDEC
  have hBC : B ≠ C := ne_of_between_ends hBDC
  -- I say that the rectangle contained by A, BC is equal to the rectangle contained by A, BD,
  -- that contained by A, DE and that contained by A, EC.
  -- For let BF be drawn from B at right angles to BC; [I. 11]
  -- let BG be made equal to A, [I. 3]
  -- through G let GH be drawn parallel to BC, [I. 31]
  /- These three sentences describe the rectangle BH contained by BC and a straight
     line BG equal to A (`exists_rect`: I.11; I.2 and I.3; I.31). It is BCHG. -/
  obtain ⟨Q, hQ, -⟩ := exists_off_line hBC []
  obtain ⟨G, H, hBCHG, hBG, -, -, hBHrect⟩ := exists_rect hBC hA hQ
  -- and through D, E, C let DK, EL, CH be drawn parallel to BG.
  /- Each parallel cuts off a rectangle (`Rectangle.cut`): DK cuts BH into BK and DH,
     and EL cuts DH into DL and EH; CH is the side of BH. -/
  obtain ⟨K, -, hDK, hBDKG, hDCHK, h₁⟩ := hBCHG.cut hBDC
  obtain ⟨L, -, hEL, hDELK, hECHL, h₂⟩ := hDCHK.cut hDEC
  -- Then BH is equal to BK, DL, EH.
  have hparts : quadArea B C H G = quadArea B D K G + quadArea D E L K + quadArea E C H L := by
    rw [h₁, h₂, add_assoc]
  -- Now BH is the rectangle A, BC, for it is contained by GB, BC, and BG is equal to A;
  have hBH : quadArea B C H G = rect A₁ A₂ B C := hBHrect.trans (rect_comm _ _ _ _)
  -- BK is the rectangle A, BD, for it is contained by GB, BD, and BG is equal to A;
  have hBK : quadArea B D K G = rect A₁ A₂ B D :=
    (hBDKG.eq_rect rfl hBG).trans (rect_comm _ _ _ _)
  -- and DL is the rectangle A, DE, for DK, that is BG [I. 34], is equal to A.
  have hDKA : ‖D K‖ = ‖A₁ A₂‖ := hDK.trans hBG
  have hDL : quadArea D E L K = rect A₁ A₂ D E :=
    (hDELK.eq_rect rfl hDKA).trans (rect_comm _ _ _ _)
  -- Similarly also EH is the rectangle A, EC.
  have hEH : quadArea E C H L = rect A₁ A₂ E C :=
    (hECHL.eq_rect rfl (hEL.trans hDKA)).trans (rect_comm _ _ _ _)
  -- Therefore the rectangle A, BC is equal to the rectangle A, BD, the rectangle A, DE and the
  -- rectangle A, EC.
  have hequal : rect A₁ A₂ B C = rect A₁ A₂ B D + rect A₁ A₂ D E + rect A₁ A₂ E C := by
    rw [← hBH, hparts, hBK, hDL, hEH]
  -- Therefore etc.
  exact hequal
  -- Q. E. D.

/-- **II.1, one cut** (companion of II.1). If the straight line BC is cut at D, the
rectangle contained by A₁A₂ and BC is equal to the rectangles contained by A₁A₂ and each
of BD, DC. II.1's construction, with one parallel drawn through D. The uncut straight line
A₁A₂ may be nothing, and then every rectangle is nothing. -/
theorem Prop1.two {A₁ A₂ B C D : Point} (h : Between B D C) :
    rect A₁ A₂ B C = rect A₁ A₂ B D + rect A₁ A₂ D C := by
  /- If A₁A₂ is nothing, all three rectangles are nothing. -/
  by_cases hA : A₁ = A₂
  · subst A₂
    simp only [rect_self_left, add_zero]
  /- The rectangle BH contained by BC and BG, equal to A₁A₂ (`exists_rect`), is cut by
     DK, parallel to BG, into BK and DH (`Rectangle.cut`); DK is equal to BG [I. 34]. -/
  have hBC : B ≠ C := ne_of_between_ends h
  obtain ⟨Q, hQ, -⟩ := exists_off_line hBC []
  obtain ⟨G, H, hBCHG, hBG, -, -, hBH⟩ := exists_rect hBC hA hQ
  obtain ⟨K, -, hDK, hBDKG, hDCHK, hparts⟩ := hBCHG.cut h
  rw [rect_comm A₁ A₂ B C, rect_comm A₁ A₂ B D, rect_comm A₁ A₂ D C, ← hBH, hparts,
    hBDKG.eq_rect rfl hBG, hDCHK.eq_rect rfl (hDK.trans hBG)]

/- The theorem Prop1.general carries the whole enunciation. -/
/-- **II.1, any number of segments** (companion of II.1). If the straight line from B to its
end is cut at any number of points in order, the rectangle contained by A₁A₂ and the whole
is equal to the rectangles contained by A₁A₂ and each of the segments. The list `ps` is
the points of section followed by the end; with no points of section it is the whole
straight line alone, and with no points at all the straight line is nothing and so is each
side. -/
theorem Prop1.general {A₁ A₂ B : Point} {ps : List Point} (h : InOrder (B :: ps)) :
    rect A₁ A₂ B (endOf B ps) =
      Magnitude.sum ((segments (B :: ps)).map fun s => rect A₁ A₂ s.1 s.2) := by
  /- Repeat the one-cut construction, taking the first segment at each step. -/
  induction ps generalizing B with
  | nil =>
      /- With no end point, both the rectangle on BB and the sum are nothing. -/
      simp only [endOf, segments, List.map, Magnitude.sum, rect_self_right]
  | cons P ps ih =>
      cases ps with
      | nil =>
          /- With no cut, BP is the whole straight line and its only segment. -/
          simp only [endOf, segments, List.map, Magnitude.sum, add_zero]
      | cons Q rest =>
          /- Cut off BP, then apply the same argument to the remaining segments. -/
          have hBP : Between B P (endOf P (Q :: rest)) :=
            InOrder.between_end h (List.cons_ne_nil Q rest)
          have hrest := ih h.2.2
          calc
            rect A₁ A₂ B (endOf B (P :: Q :: rest)) =
                rect A₁ A₂ B P + rect A₁ A₂ P (endOf P (Q :: rest)) := Prop1.two hBP
            _ = rect A₁ A₂ B P +
                Magnitude.sum ((segments (P :: Q :: rest)).map fun s => rect A₁ A₂ s.1 s.2) := by
              rw [hrest]
            _ = Magnitude.sum
                ((segments (B :: P :: Q :: rest)).map fun s => rect A₁ A₂ s.1 s.2) := rfl

/-- The check: the statement of `Prop1`, BC cut at D and E, follows from `Prop1.general`
for the points `[D, E, C]` (checked by Lean). -/
example : type_of% @Elements.BookII.Prop1 := by
  intro A₁ A₂ B C D E _ hBDE hDEC
  have h : InOrder [B, D, E, C] :=
    ⟨ne_of_between hBDE, hBDE, ne_of_between hDEC, hDEC,
      (ne_of_between (between_symm hDEC)).symm⟩
  have hgen := Prop1.general (A₁ := A₁) (A₂ := A₂) h
  simp only [endOf, segments, List.map, Magnitude.sum, add_zero] at hgen
  rw [hgen, add_assoc]

end Elements.BookII
