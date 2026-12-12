import Elements.BookI.Prop39
import Elements.BookI.Prop40
import Elements.BookI.Prop45
import Elements.BookI.Prop47
import Elements.Figure.Convex.Facts
import Elements.BookIII.Prop02
import Elements.BookIII.Prop35

/-!
# Deprecated names

A name that a release declares stays for one release after it is renamed or removed
(docs/FORMALIZATION.md, section 2, "A released name stays, or is deprecated first"). Here
it stays, marked deprecated, dated the day it reaches main and pointing to its
replacement, so that Lean warns at every use and names the replacement. A declaration
removed with nothing to replace it stays here as it was, with its proof, and Lean warns
at every use. Each may go in the release after the one that first ships it deprecated.
One lemma here is not deprecated: `Prop7.triangle`, which stands beside the four released I.7
lemmas that take their triangles from it.

The module comes after the books, since a replacement may be a proposition's companion
or corollary. `import Elements` brings it in, and no other module imports it. A name that
lived in an earlier module, such as a Book Zero lemma, is found here and not there: a
citer who imports single modules, even one that once brought the name in, adds
`import Elements.Deprecated`.
-/

namespace Elements

/-- Released in `book-III` as a Book Zero lemma (`Elements/Figure/OnCircles.lean`), and
removed on 24 October 2026 when Circle 2 was proved after III.2; III.2's corollary
`Prop2.triangle` states the same, with the same binders. -/
@[deprecated BookIII.Prop2.triangle (since := "2026-10-29")]
theorem Triangle.of_onCircle : type_of% @BookIII.Prop2.triangle :=
  @BookIII.Prop2.triangle

/-- Released in `book-III` as a Book Zero lemma (`Elements/Figure/OnCircles.lean`), and
removed on 24 October 2026 when Circle 2 was proved after III.2; III.2's corollary
`Prop2.oppositeSide` states the same, with the same binders. -/
@[deprecated Elements.BookIII.Prop2.oppositeSide (since := "2026-10-29")]
theorem exists_onCircle_oppositeSidesOf : type_of% @Elements.BookIII.Prop2.oppositeSide :=
  @Elements.BookIII.Prop2.oppositeSide

/-- Released in `book-III` as a Book Zero lemma (`Elements/Figure/OnCircles.lean`), and
removed on 24 October 2026 when Circle 2 was proved after III.2; III.2's corollary
`Prop2.sameSide` states the same, with the same binders. -/
@[deprecated Elements.BookIII.Prop2.sameSide (since := "2026-10-29")]
theorem exists_onCircle_sameSideOf : type_of% @Elements.BookIII.Prop2.sameSide :=
  @Elements.BookIII.Prop2.sameSide

/-- Released in `book-III` as a Book Zero lemma (`Elements/Figure/Areas.lean`), and removed on
14 November 2026, when the one rule for three points on a straight line,
`Tacit.area_eq_zero_of_collinear`, took the place of Metric 6 and the first half of
Diagram-area 1; the rule states the same, with the same binders. -/
@[deprecated Elements.Tacit.area_eq_zero_of_collinear (since := "2026-11-14")]
theorem area_eq_zero_of_collinear : type_of% @Elements.Tacit.area_eq_zero_of_collinear :=
  @Elements.Tacit.area_eq_zero_of_collinear

namespace BookI

open Tacit

/-- The Q-free form formerly beside I.11. Since 5 December 2026 the same
statement, with the same binders, is the main name `Prop11`. -/
@[deprecated Prop11 (since := "2026-12-05")]
theorem Prop11.euclid : type_of% @Prop11 := @Prop11

/-! ## The general statements under their main names -/

/-- The general form formerly beside I.39. Since 16 November 2026 the same statement,
with the same binders, is the main name `Prop39`. -/
@[deprecated Prop39 (since := "2026-11-16")]
theorem Prop39.general : type_of% @Prop39 := @Prop39

/-- The general form formerly beside I.40. Since 16 November 2026 the same statement,
with the same binders, is the main name `Prop40`. -/
@[deprecated Prop40 (since := "2026-11-16")]
theorem Prop40.general : type_of% @Prop40 := @Prop40

/-- The outline form formerly beside I.45. Since 16 November 2026 the same statement,
with the same binders, is the main name `Prop45`. -/
@[deprecated Prop45 (since := "2026-11-16")]
theorem Prop45.outline : type_of% @Prop45 := @Prop45

/-- The general form formerly beside I.47. Since 16 November 2026 the same statement,
with the same binders, is the main name `Prop47`. -/
@[deprecated Prop47 (since := "2026-11-16")]
theorem Prop47.general : type_of% @Prop47 := @Prop47

/-! ## The outward form of I.47 -/

/-- The outward form formerly beside I.47. Since 5 December 2026 it is
deprecated: `Prop47` proves the same equality from the three squares alone,
without these six unused side hypotheses. Its statement stays unchanged. -/
@[deprecated Prop47 +typeChanged (since := "2026-12-05")]
theorem Prop47.special {A B C D E F G H K : Point} (hABC : Triangle A B C) (hright : ∠ B A C = ∟)
    (hBDEC : Square B D E C) (_hD : OppositeSidesOf D A B C) (_hE : OppositeSidesOf E A B C)
    (hABFG : Square A B F G) (_hF : OppositeSidesOf F C A B) (_hG : OppositeSidesOf G C A B)
    (hACKH : Square A C K H) (_hK : OppositeSidesOf K B A C) (_hH : OppositeSidesOf H B A C) :
    quadArea B D E C = quadArea A B F G + quadArea A C K H := by
  exact Prop47 hABC hright hBDEC hABFG hACKH

/-! ## Two retired lemmas from I.1 and I.21 -/

/-- What Euclid sees in the figure but never says: the point C, being as far
from A and from B as they are from each other, is not on the straight line
AB. So ABC really is a triangle.

Released in `book-III` as a lemma beside I.1
(`Elements/BookI/Prop01.lean`), and removed from that file on 16 November 2026:
I.1's proof does not use it. Nothing replaces it, so it stays here as it was,
with its proof. -/
@[deprecated "Retired lemma; no replacement" (since := "2026-11-16")]
theorem Prop1.figure {A B C : Point} (hAB : A ≠ B) (hCA : ‖C A‖ = ‖A B‖)
    (hCB : ‖C B‖ = ‖A B‖) : Triangle A B C := by
  rintro ⟨L, hA, hB, hC⟩
  have hne : ‖A B‖ ≠ 0 := len_ne_zero hAB
  have hAC : ‖A C‖ = ‖A B‖ := (len_symm A C).trans hCA
  have hBC : ‖B C‖ = ‖A B‖ := (len_symm B C).trans hCB
  have hCA' : C ≠ A := fun h => hne (by rw [← hCA, h, len_self])
  have hCB' : C ≠ B := fun h => hne (by rw [← hCB, h, len_self])
  /- On one straight line, one of the three points would lie between the other two,
     and then a length would equal itself taken twice. -/
  rcases between_cases hAB hCB'.symm hCA'.symm hA hB hC with h | h | h
  · have := len_add_of_between h
    rw [hBC, hAC] at this
    exact Magnitude.add_self_ne hne this
  · have := len_add_of_between h
    rw [len_symm B A, hAC, hBC] at this
    exact Magnitude.add_self_ne hne this
  · have := len_add_of_between h
    rw [hAC, hCB] at this
    exact Magnitude.add_self_ne hne this

/-- "Let BD be drawn through to E." In Euclid's figure BD, produced beyond D,
meets the side AC at a point E between A and C.

It meets it because D lies within the angle ABC (on C's side of BA and on
A's side of BC), so the ray from B through D crosses AC (`crossbar`). And
D falls short of E, rather than beyond it: E is on AC, while B and D are
on one side of AC, so E cannot lie between them (System E, Pasch 3); and B is
not between D and E, since E is on the ray from B through D. Of three points
on a straight line one is between the other two (Between 6), so it is D.

Released in `book-III` as a lemma beside I.21
(`Elements/BookI/Prop21.lean`), and removed from that file on 16 November 2026:
I.21's proof does not use it. Book Zero's `Figures.inside_through` states the
same, with the same binders, and replaces it. It stays here as it was, with
its proof. -/
@[deprecated Elements.Figures.inside_through (since := "2026-11-16")]
theorem Prop21.through {A B C D : Point} (hD : InsideTriangle D A B C) :
    ∃ E : Point, Between B D E ∧ Between A E C :=
  /- Book Zero has this already, from the crossbar (`Figures.inside_through`). -/
  Figures.inside_through hD

/-! ## Four released lemmas that I.7's proof does not use

I.7's proof does not call the four lemmas below: they sort the places of D another
way, by the triangle it falls within. Their names are released, so they stand here, each
with its proof. Each of them takes the triangles ACD and BCD from `Prop7.triangle`, which
I.7's proof does not call either. It stands first, beside them, moved from
`Elements/BookI/Prop07.lean` on 27 November 2026 with its name, statement and proof
unchanged; it is not deprecated. -/

/-- D is a different point from C, on the same side of AB and as far from A. Then
D is not on the straight line AC, so ACD really is a triangle. Heath: "The case in
which D falls on AC or BC does not require proof" (vol. 1, p. 260). On the ray from A
through C, the point D would make one length equal to itself with something added; on the
other ray, the straight line AB would separate C from D. -/
theorem Prop7.triangle {A B C D : Point} (hCD : SameSideOf C D A B) (hCA : ‖C A‖ = ‖D A‖)
    (hne : C ≠ D) : Triangle A C D :=
  Triangle.of_sameSideOf_len_eq hCD hCA hne

/-- When D and A are on opposite sides of the straight line BC, the straight line AD
crosses BC at a point X on C's side of AB. Either X falls between B and C, and
the straight lines AD, CB cross as in Euclid's figure, or C falls between B and X,
and then C lies within the triangle ABD.

Released in `book-III` as a lemma beside I.7
(`Elements/BookI/Prop07.lean`), and removed from that file on 16 November 2026:
I.7's proof does not use it. Nothing replaces it, so it stays here as it was,
with its proof. -/
@[deprecated "Retired lemma; no replacement" (since := "2026-11-16")]
theorem Prop7.cross {A B C D : Point} {Q : Line} (hCD : SameSideOf C D A B)
    (hCA : ‖C A‖ = ‖D A‖) (hCB : ‖C B‖ = ‖D B‖) (hne : C ≠ D)
    (hBQ : OnLine B Q) (hCQ : OnLine C Q) (h : ¬ SameSide D A Q) :
    (∃ X : Point, Between A X D ∧ Between B X C) ∨ InsideTriangle C A B D := by
  have hACD : Triangle A C D := Prop7.triangle hCD hCA hne
  have hBCD : Triangle B C D := Prop7.triangle (SameSideOf.swap hCD) hCB hne
  obtain ⟨L, hAL, hBL⟩ := Postulate1 A B hCD.1
  have hs : SameSide C D L := hCD.2 L hAL hBL
  obtain ⟨R, hAR, hDR⟩ := Postulate1 A D hACD.ne₁₃
  have hAQ : ¬ OnLine A Q := fun hA => not_on_line_of_same_side (hCD.2 Q hA hBQ) hCQ
  have hDQ : ¬ OnLine D Q := fun hD => hBCD ⟨Q, hBQ, hCQ, hD⟩
  obtain ⟨hQR, X, hXQ, hXR⟩ := lines_meet_of_opposite_sides ⟨hDQ, hAQ, h⟩ hDR hAR
  have hDXA : Between D X A :=
    pasch4 hQR hXQ hXR hDR hAR hACD.ne₁₃.symm (fun e => hDQ (e ▸ hXQ))
      (fun e => hAQ (e ▸ hXQ)) h
  have hAXD : Between A X D := between_symm hDXA
  have hXL : ¬ OnLine X L := fun hX =>
    not_on_line_of_same_side (same_side_symm hs)
      ((line_unique (ne_of_between hAXD) hAR hXR hAL hX) ▸ hDR)
  have hXC : SameSide X C L :=
    same_side_trans (same_side_symm (pasch2 hAXD hAL hXL)) (same_side_symm hs)
  have hCR : ¬ OnLine C R := fun hC => hACD ⟨R, hAR, hC, hDR⟩
  have hXC' : X ≠ C := fun e => hCR (e ▸ hXR)
  have hBX : B ≠ X := fun e => hXL (e ▸ hBL)
  rcases between_cases hBX hXC' hBCD.ne₁₂ hBQ hXQ hCQ with h' | h' | h'
  · exact Or.inl ⟨X, hAXD, h'⟩
  · exact absurd hXC (pasch3 h' hBL)
  · refine Or.inr ⟨⟨hBCD.ne₁₃, fun S hBS hDS => ?_⟩, ⟨hACD.ne₁₃.symm, fun R' hDR' hAR' => ?_⟩,
      hCD⟩
    · have hCS : ¬ OnLine C S := fun hC => hBCD ⟨S, hBS, hC, hDS⟩
      have hXS : ¬ OnLine X S := fun hX => by
        have hRS : R = S := line_unique (ne_of_between hDXA) hDR hXR hDS hX
        have hAS : OnLine A S := hRS ▸ hAR
        exact not_on_line_of_same_side (same_side_symm (hCD.2 S hAS hBS)) hDS
      exact same_side_trans (same_side_symm (pasch2 h' hBS hCS)) (pasch2 hDXA hDS hXS)
    · have hXR' : OnLine X R' := on_line_of_between_ends hAXD hAR' hDR'
      have hCR' : ¬ OnLine C R' := fun hC => hACD ⟨R', hAR', hC, hDR'⟩
      exact pasch2 (between_symm h') hXR' hCR'

set_option linter.deprecated false in
/-- Where can D be? Either it falls within the triangle ABC, or C falls within the
triangle ABD, or the straight lines AD and CB cross (Euclid's figure), or AC and
DB cross (Euclid's figure with C and D exchanged).

Released in `book-III` as a lemma beside I.7
(`Elements/BookI/Prop07.lean`), and removed from that file on 16 November 2026:
I.7's proof does not use it. Nothing replaces it, so it stays here as it was,
with its proof. -/
@[deprecated "Retired lemma; no replacement" (since := "2026-11-16")]
theorem Prop7.cases {A B C D : Point} (hCD : SameSideOf C D A B) (hCA : ‖C A‖ = ‖D A‖)
    (hCB : ‖C B‖ = ‖D B‖) (hne : C ≠ D) :
    InsideTriangle D A B C ∨ InsideTriangle C A B D ∨
      (∃ X : Point, Between A X D ∧ Between B X C) ∨
      (∃ X : Point, Between A X C ∧ Between B X D) := by
  have hACD : Triangle A C D := Prop7.triangle hCD hCA hne
  have hBCD : Triangle B C D := Prop7.triangle (SameSideOf.swap hCD) hCB hne
  obtain ⟨P, hAP, hCP⟩ := Postulate1 A C hACD.ne₁₂
  obtain ⟨Q, hBQ, hCQ⟩ := Postulate1 B C hBCD.ne₁₂
  by_cases h₁ : SameSide D A Q
  · by_cases h₂ : SameSide D B P
    · refine Or.inl ⟨⟨hBCD.ne₁₂, fun Q' hBQ' hCQ' => ?_⟩,
        ⟨hACD.ne₁₂.symm, fun P' hCP' hAP' => ?_⟩, SameSideOf.symm hCD⟩
      · rw [← line_unique hBCD.ne₁₂ hBQ hCQ hBQ' hCQ']
        exact h₁
      · rw [← line_unique hACD.ne₁₂ hAP hCP hAP' hCP']
        exact h₂
    · rcases Prop7.cross (SameSideOf.swap hCD) hCB hCA hne hAP hCP h₂ with
        ⟨X, hBXD, hAXC⟩ | h
      · exact Or.inr (Or.inr (Or.inr ⟨X, hAXC, hBXD⟩))
      · exact Or.inr (Or.inl ⟨SameSideOf.swap h.2.1, SameSideOf.swap h.1,
          SameSideOf.swap h.2.2⟩)
  · rcases Prop7.cross hCD hCA hCB hne hBQ hCQ h₁ with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)

/-- Euclid's figure. When the straight lines AD and CB cross (at X), the straight line
CB falls within the angle ACD, and DA within the angle CDB. So each of those angles is
made up of two angles, and the parts ACB and ADB are not nothing.

Released in `book-III` as a lemma beside I.7
(`Elements/BookI/Prop07.lean`), and removed from that file on 16 November 2026:
I.7's proof does not use it. Nothing replaces it, so it stays here as it was,
with its proof. -/
@[deprecated "Retired lemma; no replacement" (since := "2026-11-16")]
theorem Prop7.figure {A B C D X : Point} (hCD : SameSideOf C D A B) (hCA : ‖C A‖ = ‖D A‖)
    (hCB : ‖C B‖ = ‖D B‖) (hne : C ≠ D) (hAXD : Between A X D) (hBXC : Between B X C) :
    ∠ A C D = ∠ A C B + ∠ B C D ∧ ∠ C D B = ∠ C D A + ∠ A D B ∧
      0 < ∠ A C B ∧ 0 < ∠ A D B := by
  have hACD : Triangle A C D := Prop7.triangle hCD hCA hne
  have hBCD : Triangle B C D := Prop7.triangle (SameSideOf.swap hCD) hCB hne
  obtain ⟨P, hAP, hCP⟩ := Postulate1 A C hACD.ne₁₂
  obtain ⟨Q, hBQ, hCQ⟩ := Postulate1 B C hBCD.ne₁₂
  obtain ⟨M, hCM, hDM⟩ := Postulate1 C D hne
  obtain ⟨R, hAR, hDR⟩ := Postulate1 A D hACD.ne₁₃
  obtain ⟨S, hBS, hDS⟩ := Postulate1 B D hBCD.ne₁₃
  have hXQ : OnLine X Q := on_line_of_between_ends hBXC hBQ hCQ
  have hXR : OnLine X R := on_line_of_between_ends hAXD hAR hDR
  /- First we say which points lie off which straight lines. -/
  have hAM : ¬ OnLine A M := fun h => hACD ⟨M, h, hCM, hDM⟩
  have hBP : ¬ OnLine B P := fun h => not_on_line_of_same_side (hCD.2 P hAP h) hCP
  have hDP : ¬ OnLine D P := fun h => hACD ⟨P, hAP, hCP, h⟩
  have hAS : ¬ OnLine A S := fun h =>
    not_on_line_of_same_side (same_side_symm (hCD.2 S h hBS)) hDS
  have hCS : ¬ OnLine C S := fun h => hBCD ⟨S, hBS, h, hDS⟩
  have hBR : ¬ OnLine B R := fun h =>
    not_on_line_of_same_side (same_side_symm (hCD.2 R hAR h)) hDR
  have hBM : ¬ OnLine B M := fun h => hBCD ⟨M, h, hCM, hDM⟩
  have hXM : ¬ OnLine X M := fun h =>
    hBCD ⟨Q, hBQ, hCQ, (line_unique (ne_of_between (between_symm hBXC)) hCQ hXQ hCM h) ▸ hDM⟩
  have hXP : ¬ OnLine X P := fun h =>
    hDP ((line_unique (ne_of_between hAXD) hAR hXR hAP h) ▸ hDR)
  have hXS : ¬ OnLine X S := fun h =>
    hAS ((line_unique (ne_of_between (between_symm hAXD)) hDR hXR hDS h) ▸ hAR)
  /- A and B are on the same side of CD, D and B of AC, and C and A of BD:
     each pair is joined to X without crossing the straight line. -/
  have hABM : SameSide A B M :=
    same_side_trans (pasch2 (between_symm hAXD) hDM hXM) (pasch2 (between_symm hBXC) hCM hXM)
  have hDBP : SameSide D B P :=
    same_side_trans (pasch2 hAXD hAP hXP) (pasch2 (between_symm hBXC) hCP hXP)
  have hCAS : SameSide C A S :=
    same_side_trans (pasch2 hBXC hBS hXS) (pasch2 (between_symm hAXD) hDS hXS)
  have hPM : P ≠ M := fun h => hDP (h ▸ hDM)
  have hMS : M ≠ S := fun h => hCS (h ▸ hCM)
  refine ⟨angle_add_of_inside hCP hCM hAP hDM hACD.ne₁₂.symm hne hBP hBM hPM hABM hDBP,
    angle_add_of_inside hDM hDS hCM hBS hne.symm hBCD.ne₁₃.symm hAM hAS hMS hCAS
      (same_side_symm hABM), ?_, ?_⟩
  · exact (Triangle.of_line hAP hCP hACD.ne₁₂ hBP).angle_pos
  · exact (Triangle.of_line hAR hDR hACD.ne₁₃ hBR).angle_pos

/-- The case Euclid leaves out, answered as Proclus answers it (Heath, vol. 1, p. 260). If
D falls within the triangle ABC, produce AC, AD to E, F. Since AC is equal to
AD, the angles ECD, FDC under the base of the triangle ACD are equal [I. 5]. But the
angle ECD is greater than the angle BCD, so the angle BDC is greater by far than the
angle BCD; and, since DB is equal to CB, it is also equal to it [I. 5].

Released in `book-III` as a lemma beside I.7
(`Elements/BookI/Prop07.lean`), and removed from that file on 16 November 2026:
I.7's proof does not use it. Nothing replaces it, so it stays here as it was,
with its proof, save that it applies I.5 as I.5 is now stated. -/
@[deprecated "Retired lemma; no replacement" (since := "2026-11-16")]
theorem Prop7.within {A B C D : Point} (hCD : SameSideOf C D A B) (hCA : ‖C A‖ = ‖D A‖)
    (hCB : ‖C B‖ = ‖D B‖) (hne : C ≠ D) (hD : InsideTriangle D A B C) : False := by
  have hACD : Triangle A C D := Prop7.triangle hCD hCA hne
  have hBCD : Triangle B C D := Prop7.triangle (SameSideOf.swap hCD) hCB hne
  obtain ⟨L, hAL, hBL⟩ := Postulate1 A B hCD.1
  obtain ⟨P, hAP, hCP⟩ := Postulate1 A C hACD.ne₁₂
  obtain ⟨Q, hBQ, hCQ⟩ := Postulate1 B C hBCD.ne₁₂
  obtain ⟨M, hCM, hDM⟩ := Postulate1 C D hne
  obtain ⟨R, hAR, hDR⟩ := Postulate1 A D hACD.ne₁₃
  obtain ⟨S, hBS, hDS⟩ := Postulate1 B D hBCD.ne₁₃
  have hDAQ : SameSide D A Q := hD.1.2 Q hBQ hCQ
  have hDBP : SameSide D B P := hD.2.1.2 P hCP hAP
  have hDCL : SameSide D C L := same_side_symm (hCD.2 L hAL hBL)
  /- We produce AC, AD to E and F. [Post. 2] -/
  obtain ⟨E, hEP, hACE, -⟩ := Postulate2 hAP hCP hACD.ne₁₂ []
  obtain ⟨F, hFR, hADF, -⟩ := Postulate2 hAR hDR hACD.ne₁₃ []
  have hEC : E ≠ C := ne_of_between (between_symm hACE)
  have hFD : F ≠ D := ne_of_between (between_symm hADF)
  /- First we say which points lie off which straight lines. -/
  have hAM : ¬ OnLine A M := fun h => hACD ⟨M, h, hCM, hDM⟩
  have hBM : ¬ OnLine B M := fun h => hBCD ⟨M, h, hCM, hDM⟩
  have hBP : ¬ OnLine B P := fun h => not_on_line_of_same_side (hCD.2 P hAP h) hCP
  have hDP : ¬ OnLine D P := fun h => hACD ⟨P, hAP, hCP, h⟩
  have hAS : ¬ OnLine A S := fun h =>
    not_on_line_of_same_side (same_side_symm (hCD.2 S h hBS)) hDS
  have hCS : ¬ OnLine C S := fun h => hBCD ⟨S, hBS, h, hDS⟩
  have hEM : ¬ OnLine E M := fun h => hDP ((line_unique hEC hEP hCP h hCM) ▸ hDM)
  have hFM : ¬ OnLine F M := fun h => hAM ((line_unique hFD hFR hDR h hDM) ▸ hAR)
  have hFS : ¬ OnLine F S := fun h => hAS ((line_unique hFD hFR hDR h hDS) ▸ hAR)
  /- With D within the angle ACB, the straight line CD separates A from B; with
     D within the angle ABC, the straight line BD separates A from C. (System E,
     Triple incidence 1.) -/
  have hABM : ¬ SameSide A B M :=
    triple_incidence1 hCP hCM hCQ hAP hDM hBQ hDBP (same_side_symm hDAQ)
  have hACS : ¬ SameSide A C S :=
    triple_incidence1 hBL hBS hBQ hAL hDS hCQ hDCL (same_side_symm hDAQ)
  /- So E, beyond C, is on B's side of CD; and F, beyond D, is on B's side of
     CD and on C's side of BD. -/
  have hEBM : SameSide E B M :=
    same_side_of_opposite_sides ⟨hAM, hEM, pasch3 hACE hCM⟩ ⟨hAM, hBM, hABM⟩
  have hBFM : SameSide B F M :=
    same_side_of_opposite_sides ⟨hAM, hBM, hABM⟩ ⟨hAM, hFM, pasch3 hADF hDM⟩
  have hCFS : SameSide C F S :=
    same_side_of_opposite_sides ⟨hAS, hCS, hACS⟩ ⟨hAS, hFS, pasch3 hADF hDS⟩
  have hPM : P ≠ M := fun h => hDP (h ▸ hDM)
  have hSM : S ≠ M := fun h => hCS (h ▸ hCM)
  /- CB falls within the angle ECD, and DF within the angle BDC. -/
  have hECD : ∠ E C D = ∠ E C B + ∠ B C D :=
    angle_add_of_inside hCP hCM hEP hDM hEC.symm hne hBP hBM hPM hEBM hDBP
  have hBDC : ∠ B D C = ∠ B D F + ∠ F D C :=
    angle_add_of_inside hDS hDM hBS hCM hBCD.ne₁₃.symm hne.symm hFS hFM hSM hBFM hCFS
  have hECB : 0 < ∠ E C B := (Triangle.of_line hEP hCP hEC hBP).angle_pos
  have hBDF : 0 < ∠ B D F := (Triangle.of_line hBS hDS hBCD.ne₁₃ hFS).angle_pos
  /- Since AC is equal to AD, the angles ECD, FDC under the base are equal. [I. 5] -/
  have hAC_AD : ‖A C‖ = ‖A D‖ := by rw [len_symm A C, hCA, len_symm D A]
  have hunder : ∠ D C E = ∠ C D F := (Prop5 hACD hAC_AD).2 hACE hADF
  /- But the angle ECD is greater than the angle BCD; [C.N. 5] -/
  have h₁ : ∠ B C D < ∠ E C D := by
    rw [hECD, add_comm]
    exact CommonNotion5 hECB
  /- therefore the angle FDC is also greater than the angle BCD. -/
  have h₂ : ∠ B C D < ∠ F D C := by
    rw [← angle_symm hne hFD, ← hunder, ← angle_symm hEC hne.symm]
    exact h₁
  /- Therefore the angle BDC is greater by far than the angle BCD. [C.N. 5] -/
  have h₃ : ∠ B C D < ∠ B D C := by
    refine lt_trans h₂ ?_
    rw [hBDC, add_comm]
    exact CommonNotion5 hBDF
  /- Again, since DB is equal to CB, the angles at the base of the triangle BDC are equal:
     the angle BDC is equal to the angle BCD. [I. 5] -/
  have hBC_BD : ‖B C‖ = ‖B D‖ := by rw [len_symm B C, hCB, len_symm D B]
  have hbase : ∠ B C D = ∠ B D C := Prop5.base hBCD hBC_BD
  /- Therefore the same angle BDC is both greater than and equal to the angle BCD: which is
     impossible. -/
  rw [hbase] at h₃
  exact lt_irrefl _ h₃

/-- Where does F fall? Since F lies within the angle EDG, the straight line DF,
drawn on, crosses EG at some point X (`crossbar`). Then either F is X, and lies
on EG; or F is short of X, within the triangle DEG; or F is beyond X, on
the far side of EG from D, and EFG is a triangle. The last is Euclid's figure.
I.24's proof, with Simson's words, needs only the last placing, which
`Prop24.below` gives.

Released in `book-III` as a lemma beside I.24
(`Elements/BookI/Prop24.lean`), and removed from that file on 16 November 2026:
I.24's proof uses only the placing that `Prop24.below` gives. It stays here
as it was, with its proof. -/
@[deprecated "Use Elements.BookI.Prop24.below for I.24's placing" (since := "2026-10-29")]
theorem Prop24.cases {D E F G : Point} (hGF : SameSideOf G F D E) (hFE : SameSideOf F E D G) :
    Between E F G ∨ InsideTriangle F G D E ∨
      ∃ X : Point, Between E X G ∧ Between D X F ∧ Triangle E G F := by
  obtain ⟨X, hEXG, hX⟩ := crossbar hGF.symm hFE
  have hDEG : Triangle D E G := hGF.triangle
  obtain ⟨N, hE_N, hG_N⟩ := Postulate1 E G hDEG.ne₂₃
  have hX_N : OnLine X N := on_line_of_between_ends hEXG hE_N hG_N
  have hD_N : ¬ OnLine D N := hDEG.bca.off_line hE_N hG_N
  by_cases hXF : X = F
  · subst hXF
    exact Or.inl hEXG
  obtain ⟨hDF, hXD, ⟨L, hD_L, hF_L, hX_L⟩, hXDF⟩ := hX
  /- F is off EG: otherwise DF and EG would be one straight line, through D. -/
  have hF_N : ¬ OnLine F N := fun hF_N => hD_N (line_unique hXF hX_L hF_L hX_N hF_N ▸ hD_L)
  rcases between_cases hXD.symm hXF hDF hD_L hX_L hF_L with hDXF | hb | hDFX
  · exact Or.inr (Or.inr ⟨X, hEXG, hDXF, Triangle.of_line hE_N hG_N hDEG.ne₂₃ hF_N⟩)
  · exact absurd hb hXDF
  · /- F is on D's side of EG (Pasch 2), and within the angle EDG. -/
    exact Or.inr (Or.inl ⟨hGF.symm,
      SameSideOf.of_line hDEG.ne₂₃ hE_N hG_N (pasch2 (between_symm hDFX) hX_N hF_N), hFE.swap⟩)

/-- One case Euclid leaves out, which Proclus supplies, as Heath reports under I.35:
when E lies between A and D. It is a case of `Prop35.trapezium`.

Released in `book-III` as a lemma beside I.35
(`Elements/BookI/Prop35.lean`), and removed from that file on 16 November 2026:
I.35's proof uses `Prop35.trapezium` directly, which covers this case. It stays
here as it was, with its proof. -/
@[deprecated "Use Elements.BookI.Prop35.trapezium, which covers this case" (since := "2026-11-16")]
theorem Prop35.between {A B C D E F : Point} (h₁ : Parallelogram A B C D)
    (h₂ : Parallelogram E B C F)
    {AF : Line} (hA : OnLine A AF) (hD : OnLine D AF) (hE : OnLine E AF) (hF : OnLine F AF)
    (hAED : Between A E D) :
    quadArea A B C D = quadArea E B C F :=
  Prop35.trapezium h₁ h₂ hA hD hE hF
    (SameSideOf.of_onRay (OnRay.of_between hAED) h₁.sameSideOf.symm).symm

/-- The other arrangement Euclid leaves out: when E is D. It is a case of
`Prop35.trapezium`.

Released in `book-III` as a lemma beside I.35
(`Elements/BookI/Prop35.lean`), and removed from that file on 16 November 2026:
I.35's proof uses `Prop35.trapezium` directly, which covers this case. It stays
here as it was, with its proof. -/
@[deprecated "Use Elements.BookI.Prop35.trapezium, which covers this case" (since := "2026-11-16")]
theorem Prop35.same {A B C D F : Point} (h₁ : Parallelogram A B C D) (h₂ : Parallelogram D B C F)
    {AF : Line} (hA : OnLine A AF) (hD : OnLine D AF) (hF : OnLine F AF) :
    quadArea A B C D = quadArea D B C F :=
  Prop35.trapezium h₁ h₂ hA hD hD hF h₁.sameSideOf

/-- A lemma formerly beside I.6. Since 21 November 2026, `Triangle.of_between_left`
does this step, in a statement of its own. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.Triangle.of_between_left +typeChanged (since := "2026-11-21")]
theorem Prop6.figure {A B C D : Point} (hABC : Triangle A B C) (hBDA : Between B D A) :
    Triangle B D C :=
  hABC.bac.of_between_left hBDA

/-- A lemma formerly beside I.7. Since 21 November 2026, `SameSideOf.crossbar_or`
states the same fact under its own name. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.SameSideOf.crossbar_or (since := "2026-11-21")]
theorem Prop7.meets {A B C D : Point} (hCD : SameSideOf C D A B) (hACD : Triangle A C D) :
    (∃ Y : Point, Between B Y C ∧ OnRay Y A D) ∨ (∃ Y : Point, Between B Y D ∧ OnRay Y A C) :=
  hCD.crossbar_or hACD

/-- A lemma formerly beside I.9. Since 21 November 2026, `SameSideOf.of_between_line`
does this step, in a statement of its own. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.SameSideOf.of_between_line +typeChanged (since := "2026-11-21")]
theorem Prop9.side {A B C D E F M : Point} (hBAC : Triangle B A C) (hADB : Between A D B)
    (hAEC : Between A E C) (hDME : Between D M E) (hAMF : Between A M F) :
    SameSideOf F C A B := by
  obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B hBAC.ne₁₂.symm
  exact SameSideOf.of_onRay (OnRay.of_beyond hAMF)
    (SameSideOf.of_between_line ⟨AB, hA_AB, hB_AB, on_line_of_between_ends hADB hA_AB hB_AB⟩
      (SameSideOf.of_onRay (OnRay.of_between hAEC) (sameSideOf_self hBAC.bac)) hDME)

/-- A lemma formerly beside I.13. Since 21 November 2026, `SameSideOf.within_adjacent`
states the same fact under its own name. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.SameSideOf.within_adjacent (since := "2026-11-21")]
theorem Prop13.within {A B C D E : Point} (hCBD : Between C B D) (hAE : SameSideOf A E B C)
    (hAC : SameSideOf A C B E) : SameSideOf E A B D ∧ SameSideOf E D B A :=
  SameSideOf.within_adjacent hCBD hAE hAC

/-- A lemma formerly beside I.13. Since 21 November 2026, `OppositeSidesOf.sameSideOf_or`
does this step, in a statement of its own. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.OppositeSidesOf.sameSideOf_or +typeChanged (since := "2026-11-21")]
theorem Prop13.cases {A B C D E : Point} (hCBD : Between C B D) (hEA : SameSideOf E A C D)
    (hCBE : ∠ C B E = ∟) (hEBD : ∠ E B D = ∟) (hne : ∠ C B A ≠ ∠ A B D) :
    SameSideOf A C B E ∨ SameSideOf A D B E := by
  have hCB := ne_of_between hCBD
  have hDB := ne_of_between (between_symm hCBD)
  obtain ⟨CD, hC_CD, hD_CD⟩ := Postulate1 C D hEA.1
  have hB_CD := on_line_of_between_ends hCBD hC_CD hD_CD
  have hAE_BC : SameSideOf A E B C :=
    hEA.symm.of_collinear ⟨CD, hC_CD, hD_CD, hB_CD⟩ ⟨CD, hC_CD, hD_CD, hC_CD⟩ hCB.symm
  have hBEA : Triangle B E A := fun hcol => by
    have hA_ray : OnRay A B E := OnRay.of_sameSideOf hAE_BC hcol hAE_BC.triangle.ne₁₃.symm
    exact hne (by rw [angle_onRay_right hA_ray hCB, angle_onRay_left hA_ray hDB, hCBE, hEBD])
  exact (OppositeSidesOf.of_between hAE_BC.symm.triangle.cab hCBD).swap.sameSideOf_or hBEA

/-- A lemma formerly beside I.15. Since 21 November 2026, `Triangle.of_between_left`
does this step, in a statement of its own. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.Triangle.of_between_left +typeChanged (since := "2026-11-21")]
theorem Prop15.figure {A B C D E : Point} (hAEB : Between A E B) (hCED : Between C E D)
    (hC : ¬ Collinear A B C) : Triangle C D A ∧ Triangle A B D :=
  let hAEC : Triangle A E C := Triangle.of_between_left hC hAEB
  ⟨hAEC.cba.of_between_extend hCED, (hAEC.cba.of_between_beyond hCED).cab.of_between_extend hAEB⟩

/-- A lemma formerly beside I.16. Since 21 November 2026, `SameSideOf.of_onRay`
does this step, in a statement of its own. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.SameSideOf.of_onRay +typeChanged (since := "2026-11-21")]
theorem Prop16.within {A B C D E F : Point} (hABC : Triangle A B C) (hBCD : Between B C D)
    (hAEC : Between A E C) (hBEF : Between B E F) :
    SameSideOf F D C E ∧ SameSideOf F E C D := by
  have hCEB := hABC.cab.of_between_left (between_symm hAEC)
  have hFD : SameSideOf F D C E :=
    (OppositeSidesOf.of_between hCEB hBEF).sameSideOf
      (OppositeSidesOf.of_between hCEB.bac hBCD).swap
  obtain ⟨L, hB_L, hC_L, hD_L⟩ := collinear_of_between hBCD
  have hFE : SameSideOf F E C D :=
    (sameSideOf_congr_collinear hABC.ne₂₃.symm (ne_of_between (between_symm hBCD))
      ⟨L, hC_L, hB_L, hD_L⟩).2
      (SameSideOf.of_onRay (OnRay.of_beyond hBEF) (sameSideOf_self hCEB.cab)).swap
  exact ⟨hFD, hFE⟩

/-- A lemma formerly beside I.30. Since 21 November 2026, `exists_point_on_line_same_side`
states the same fact under its own name. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.exists_point_on_line_same_side (since := "2026-11-21")]
theorem Prop30.point_on_side {L T : Line} {G P : Point}
    (hGL : OnLine G L) (hGT : OnLine G T) (hLT : L ≠ T) (hP : ¬ OnLine P T) :
    ∃ A : Point, OnLine A L ∧ SameSide A P T :=
  exists_point_on_line_same_side hGL hGT hLT hP

/-- A lemma formerly beside I.35. Since 21 November 2026, `Parallelogram.between_of_sameSideOf`
does this step, in a statement of its own. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.Parallelogram.between_of_sameSideOf +typeChanged (since := "2026-11-21")]
theorem Prop35.order {A B C D E F : Point} (_h₁ : Parallelogram A B C D)
    (h₂ : Parallelogram E B C F) {AF : Line} (hA : OnLine A AF) (_hD : OnLine D AF)
    (hE : OnLine E AF) (hF : OnLine F AF) (hCE : SameSideOf C E A B) :
    Between A E F ∧ ∃ Y : Point, Between A Y C ∧ Between B Y E :=
  h₂.between_of_sameSideOf hA hE hF hCE

/-- A lemma formerly beside I.35. Since 21 November 2026, `Parallelogram.sameBase_cross`
states the same fact under its own name. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.Parallelogram.sameBase_cross (since := "2026-11-21")]
theorem Prop35.figure {A B C D E F : Point} (h₁ : Parallelogram A B C D)
    (h₂ : Parallelogram E B C F) {AF : Line} (hA : OnLine A AF) (hD : OnLine D AF)
    (hF : OnLine F AF) (hADE : Between A D E) :
    ∃ G : Point, Between E G B ∧ Between D G C ∧ Between D E F :=
  h₁.sameBase_cross h₂ hA hD hF hADE

/-- A lemma formerly beside I.43. Since 21 November 2026, `Triangle.area_cut_complement`
states the same fact under its own name. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.Triangle.area_cut_complement (since := "2026-11-21")]
theorem Prop43.cut {A B C E G K : Point} (hABC : Triangle A B C) (hK : Between A K C)
    (hE : Between A E B) (hG : Between B G C) :
    △ A B C = △ A E K + quadArea E B G K + △ K G C :=
  hABC.area_cut_complement hK hE hG

/-- A lemma formerly beside I.22. Since 21 November 2026, `Magnitude.ne_zero_of_triangle_lt`
states the same fact under its own name. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.Magnitude.ne_zero_of_triangle_lt (since := "2026-11-21")]
theorem Prop22.ne_zero {k : Kind} {a b c : Magnitude k} (h₁ : c < a + b) (h₂ : b < a + c) :
    a ≠ 0 :=
  Elements.Magnitude.ne_zero_of_triangle_lt h₁ h₂

/-- A lemma formerly beside I.22. Since 21 November 2026, `produce_longer_any`
states the same fact under its own name. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.produce_longer_any (since := "2026-11-21")]
theorem Prop22.room {D F X₁ X₂ : Point} (hDF : D ≠ F) (hX : X₁ ≠ X₂) :
    ∃ Z : Point, Between D F Z ∧ ‖X₁ X₂‖ < ‖F Z‖ :=
  Elements.produce_longer_any hDF hX

/-- A lemma formerly beside I.22. Since 21 November 2026, `CirclesMeet.of_triangle_ineq`
does this step, in a statement of its own. The old name stays, deprecated,
and may go in the release after the one that first ships it deprecated. -/
@[deprecated Elements.CirclesMeet.of_triangle_ineq +typeChanged (since := "2026-11-21")]
theorem Prop22.meet {D F G H : Point} {α β : Circle} (_hFGH : Between F G H)
    (hF_α : Centre F α) (hD_α : OnCircle D α) (hG_β : Centre G β) (hH_β : OnCircle H β)
    (h₁ : ‖G H‖ < ‖F D‖ + ‖F G‖) (h₂ : ‖F G‖ < ‖F D‖ + ‖G H‖)
    (h₃ : ‖F D‖ < ‖F G‖ + ‖G H‖) : CirclesMeet β α :=
  Elements.CirclesMeet.of_triangle_ineq hG_β hH_β hF_α hD_α
    (by rw [len_symm G F, add_comm ‖G H‖ ‖F G‖]; exact h₃)
    (by rw [len_symm G F, add_comm ‖G H‖ ‖F D‖]; exact h₂)
    (by rw [len_symm G F, add_comm ‖F G‖ ‖F D‖]; exact h₁)

end BookI

namespace BookIII

open Tacit

/-- This is Euclid's argument for one straight line AC through a point E other than the
centre F: the rectangle contained by AE, EC, together with the square on FE, is equal to the
square on FC. It covers the intermediate cases, where the straight line passes through the
centre or E is the foot of the perpendicular. Released in `book-III` as a lemma of III.35
(`Elements/BookIII/Prop35.lean`), and removed from that file on 14 November 2026, when
III.35's proof came to write this argument once under Euclid's own sentences and to use it
there for AC and, at "For the same reason", for DB. Nothing replaces it, so it stays here
as it was, with its proof. -/
@[deprecated "Retired helper; no replacement" (since := "2026-11-14")]
theorem Prop35.cut {A C E F : Point} {α : Circle} (hF : Centre F α) (hA : OnCircle A α)
    (hC : OnCircle C α) (hAEC : Between A E C) (hEF : E ≠ F) :
    rect A E E C + sq F E = sq F C := by
  have hAC : A ≠ C := ne_of_between_ends hAEC
  obtain ⟨L, hA_L, hC_L⟩ := Postulate1 A C hAC
  have hE_L : OnLine E L := on_line_of_between_ends hAEC hA_L hC_L
  by_cases hF_AC : Collinear A C F
  · /- When AC passes through the centre, F bisects it, and II.5 applies there. -/
    obtain ⟨M, hA_M, hC_M, hF_M⟩ := hF_AC
    have hAFC : Between A F C :=
      between_of_inside_chord hF_M hA_M hC_M (centre_inside hF) hA hC hAC
    have hAF : ‖A F‖ = ‖F C‖ := by
      rw [len_symm A F]
      exact Definition15 hF hA hC
    exact BookII.Prop5 hAFC hAF hAEC hEF
  · /- The perpendicular from F, drawn by I.12, falls within AC (`foot_between`). -/
    obtain ⟨G, hG, hFG⟩ := BookI.Prop12 hAC hF_AC
    have hAGC : Between A G C := foot_between hF hA hC hF_AC hG hFG
    have hG_L : OnLine G L := on_line_of_between_ends hAGC hA_L hC_L
    have hF_L : ¬ OnLine F L := Triangle.off_line hF_AC hA_L hC_L
    have hFG' : F ≠ G := fun e => hF_L (e ▸ hG_L)
    have hAGF : ∠ A G F = ∟ := by
      rw [angle_symm (ne_of_between hAGC) hFG']
      exact hFG A ⟨L, hA_L, hC_L, hA_L⟩ (ne_of_between hAGC)
    have hCGF : ∠ C G F = ∟ := by
      rw [angle_symm (ne_of_between (between_symm hAGC)) hFG']
      exact hFG C ⟨L, hA_L, hC_L, hC_L⟩ (ne_of_between (between_symm hAGC))
    /- It bisects AC [III. 3]. -/
    have hAG : ‖A G‖ = ‖G C‖ := (Prop3 hF hA hC hAGC hF_AC).2 ⟨hAGF, hCGF⟩
    /- AC is cut into equal parts at G and unequal parts at E [II. 5]; if E is G, the
       square on EG is nothing. -/
    have h5 : rect A E E C + sq E G = sq G C := by
      by_cases hEG : E = G
      · subst hEG
        rw [sq_self, add_zero]
        exact rect_congr hAG rfl
      · rw [sq_symm E G]
        exact BookII.Prop5 hAGC hAG hAEC hEG
    /- The square on GF is added to each. -/
    have hadd : rect A E E C + sq E G + sq G F = sq G C + sq G F :=
      CommonNotion2 h5 rfl
    /- The two right triangles replace the pairs of squares [I. 47]. -/
    have hFE : sq F E = sq E G + sq G F := by
      by_cases hEG : E = G
      · subst hEG
        rw [sq_self, add_comm, add_zero, sq_symm]
      · have t : Triangle G F E :=
          (Triangle.of_line hG_L hE_L (Ne.symm hEG) hF_L).acb
        rw [BookI.Prop47.sq t (hFG E ⟨L, hA_L, hC_L, hE_L⟩ hEG),
          sq_symm G E, sq_symm F G]
        ac_rfl
    have hFC : sq F C = sq G C + sq G F := by
      have hCG : C ≠ G := ne_of_between (between_symm hAGC)
      have t : Triangle G F C :=
        (Triangle.of_line hG_L hC_L (Ne.symm hCG) hF_L).acb
      rw [BookI.Prop47.sq t (hFG C ⟨L, hA_L, hC_L, hC_L⟩ hCG), sq_symm F G]
      ac_rfl
    rw [hFE, hFC, ← add_assoc]
    exact hadd

end BookIII

end Elements
