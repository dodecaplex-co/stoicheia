import Elements.Figure.Basics
import Elements.BookIII.Squares
import Elements.BookI.Prop10
import Elements.BookI.Prop11
import Elements.BookI.Prop13
import Elements.BookI.Prop17
import Elements.BookIII.Prop01
import Elements.BookIII.Prop02
import Elements.BookIII.Prop06

/-!
# Book III, Proposition 10

Euclid's text, in Heath's translation: [`heath/III/10.md`](../../heath/III/10.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

The statement is positive, and of circles that meet, as Heath reads the proof (vol. 2,
p. 23): two circles with three distinct points in common have the same points
(`SameCircle`). The proof is Euclid's as far as the one centre P. Its last step is not his:
he ends by III.5, of circles that cut, and the Lean by the proposition into which Heath
combines III.5 and III.6 (vol. 2, p. 12; `Prop6.combined`).
-/

namespace Elements.BookIII

open Tacit

/-- If the angle BKC is right, so is the angle BKX for any other point X of the straight
line KC, on either side of K. -/
theorem Prop10.right_on_line {B K C X : Point} {N : Line} (hK : OnLine K N) (hC : OnLine C N)
    (hX : OnLine X N) (hKC : K ≠ C) (hXK : X ≠ K) (hB : ¬ OnLine B N) (hBKC : ∠ B K C = ∟) :
    ∠ B K X = ∟ :=
  right_of_onLine hK hC hX hKC hXK hB hBKC

/-- The straight lines at right angles to BH at K and to BG at L have at most one
common point. Euclid takes for granted that they are two straight lines; as in III.9
(`Prop9.apart`), were they one, the triangle BKL would have two right angles. -/
theorem Prop10.meet_once {B G H K L C O P Q : Point} (hBHG : Triangle B H G)
    (hBKH : Between B K H) (hBLG : Between B L G)
    (hC : ¬ Collinear B H C) (hBKC : ∠ B K C = ∟) (hO : ¬ Collinear B G O)
    (hBLO : ∠ B L O = ∟)
    (hKCP : Collinear K C P) (hKCQ : Collinear K C Q) (hLOP : Collinear L O P)
    (hLOQ : Collinear L O Q) : P = Q := by
  refine Classical.byContradiction fun hPQ => ?_
  obtain ⟨M₁, hK₁, hC₁, hP₁⟩ := hKCP
  obtain ⟨M₂, hK₂, hC₂, hQ₂⟩ := hKCQ
  obtain ⟨M₃, hL₃, hO₃, hP₃⟩ := hLOP
  obtain ⟨M₄, hL₄, hO₄, hQ₄⟩ := hLOQ
  obtain ⟨BH, hB_BH, hH_BH⟩ := Postulate1 B H (ne_of_between_ends hBKH)
  have hK_BH := on_line_of_between_ends hBKH hB_BH hH_BH
  obtain ⟨BG, hB_BG, hG_BG⟩ := Postulate1 B G (ne_of_between_ends hBLG)
  have hL_BG := on_line_of_between_ends hBLG hB_BG hG_BG
  have hKC : K ≠ C := fun e => hC ⟨BH, hB_BH, hH_BH, e ▸ hK_BH⟩
  have hLO : L ≠ O := fun e => hO ⟨BG, hB_BG, hG_BG, e ▸ hL_BG⟩
  obtain rfl := line_unique hKC hK₁ hC₁ hK₂ hC₂
  obtain rfl := line_unique hLO hL₃ hO₃ hL₄ hO₄
  obtain rfl := line_unique hPQ hP₁ hQ₂ hP₃ hQ₄
  /- Now one straight line, M₁, passes through K, C, L and O. -/
  have hKL : K ≠ L := by
    rintro rfl
    have hBK : B ≠ K := ne_of_between hBKH
    exact hBHG ⟨BH, hB_BH, hH_BH, (line_unique hBK hB_BG hL_BG hB_BH hK_BH) ▸ hG_BG⟩
  have hB : ¬ OnLine B M₁ := fun hB =>
    hC ⟨BH, hB_BH, hH_BH,
      (line_unique (ne_of_between hBKH) hB hK₁ hB_BH hK_BH) ▸ hC₁⟩
  exact not_two_perpendiculars hK₁ hL₃ hKL hB
    (right_of_onLine hK₁ hC₁ hL₃ hKC hKL.symm hB hBKC)
    (right_of_onLine hL₃ hO₃ hK₁ hLO hKL hB hBLO)

/-- A circle does not cut a circle at more points than two. -/
theorem Prop10 {B G H : Point} {ABC DEF : Circle}
    (hB₁ : OnCircle B ABC) (hB₂ : OnCircle B DEF)
    (hG₁ : OnCircle G ABC) (hG₂ : OnCircle G DEF) (hH₁ : OnCircle H ABC)
    (hH₂ : OnCircle H DEF) (hBG : B ≠ G) (hBH : B ≠ H) (hGH : G ≠ H) :
    SameCircle ABC DEF := by
  -- For, if possible, let the circle ABC cut the circle DEF at more points than two, namely B,
  -- G, F, H;
  refine Classical.byContradiction fun hne => ?_
  /- Three common points suffice; Euclid never uses the fourth, F. -/
  have hBHG : Triangle B H G := Prop2.triangle hB₁ hH₁ hG₁ hBH hGH.symm hBG
  -- let BH, BG be joined and bisected at the points K, L,
  obtain ⟨BH, hB_BH, hH_BH⟩ := Postulate1 B H hBH
  obtain ⟨BG, hB_BG, hG_BG⟩ := Postulate1 B G hBG
  obtain ⟨K, hBKH, hBK⟩ := BookI.Prop10 hBH
  obtain ⟨L, hBLG, hBL⟩ := BookI.Prop10 hBG
  have hK_BH := on_line_of_between_ends hBKH hB_BH hH_BH
  have hL_BG := on_line_of_between_ends hBLG hB_BG hG_BG
  -- and from K, L let KC, LM be drawn at right angles to BH, BG and carried through to the
  -- points A, E.
  /- The argument needs only a point of each perpendicular besides K and L, never where
     the perpendicular meets the circle; so C and O are the points I.11 gives, off BH and
     off BG, and A and E are not named. -/
  obtain ⟨C, hCG, hKC⟩ := BookI.Prop11.construction hBH ⟨BH, hB_BH, hH_BH, hK_BH⟩ hBHG
  obtain ⟨O, hOH, hLO⟩ := BookI.Prop11.construction hBG ⟨BG, hB_BG, hG_BG, hL_BG⟩ hBHG.acb
  have hBKC : ∠ B K C = ∟ := hKC B ⟨BH, hB_BH, hH_BH, hB_BH⟩ (ne_of_between hBKH)
  have hBLO : ∠ B L O = ∟ := hLO B ⟨BG, hB_BG, hG_BG, hB_BG⟩ (ne_of_between hBLG)
  have hC_off : ¬ Collinear B H C := hCG.triangle
  have hO_off : ¬ Collinear B G O := hOH.triangle
  -- Then, since in the circle ABC a straight line AC cuts a straight line BH into two equal
  -- parts and at right angles,
  -- the centre of the circle ABC is on AC. [III. 1, Por.]
  obtain ⟨P, hP⟩ := exists_centre ABC
  have hP_AC : Collinear K C P := Prop1.porism hP hB₁ hH₁ hBKH hBK hC_off hBKC
  -- Again, since in the same circle ABC a straight line NO cuts a straight line BG into two
  -- equal parts and at right angles,
  -- the centre of the circle ABC is on NO.
  have hP_NO : Collinear L O P := Prop1.porism hP hB₁ hG₁ hBLG hBL hO_off hBLO
  -- But it was also proved to be on AC, and the straight lines AC, NO meet at no point except
  -- at P;
  /- AC and NO are two straight lines (`Prop10.meet_once`), so any point on both is P,
     even if P is K or L. -/
  have hmeet : ∀ Q : Point, Collinear K C Q → Collinear L O Q → Q = P :=
    fun Q hQ_AC hQ_NO =>
      Prop10.meet_once hBHG hBKH hBLG hC_off hBKC hO_off hBLO hQ_AC hP_AC hQ_NO hP_NO
  -- therefore the point P is the centre of the circle ABC.
  /- The centre the rule gives the circle ABC has already been named P. -/
  -- Similarly we can prove that P is also the centre of the circle DEF;
  obtain ⟨P', hP'⟩ := exists_centre DEF
  have hP'_AC : Collinear K C P' := Prop1.porism hP' hB₂ hH₂ hBKH hBK hC_off hBKC
  have hP'_NO : Collinear L O P' := Prop1.porism hP' hB₂ hG₂ hBLG hBL hO_off hBLO
  obtain rfl : P' = P := hmeet P' hP'_AC hP'_NO
  -- therefore the two circles ABC, DEF which cut one another have the same centre P: which is
  -- impossible. [III. 5]
  /- Here the Lean is not Euclid's. His circles cut one another by his supposition, and he
     ends by III.5. Ours, as Heath reads the proof (vol. 2, p. 23), are given only common
     points, and are supposed not to have the same points. So the last step is the
     proposition into which Heath combines III.5 and III.6, which Euclid does not state:
     circumferences that meet at a point, unless the circles "coincide altogether", cannot
     have the same centre (vol. 2, p. 12; `Prop6.combined`, proved after III.6 by the
     argument of III.5). -/
  exact Prop6.combined hne hB₁ hB₂ ⟨hP, hP'⟩
  -- Therefore etc.
  -- Q. E. D.

end Elements.BookIII
