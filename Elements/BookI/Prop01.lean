import Elements.Figure.Basics

/-!
# Book I, Proposition 1

Euclid's text, in Heath's translation: [`heath/I/01.md`](../../heath/I/01.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

The main statement is Euclid's problem: an equilateral triangle on AB. Its
`Prop1.construction` helper keeps the construction and proof below, including
the choice of the side of a given point P when P is off AB. Euclid uses that
choice without saying so in I.9, where the triangle is to fall on the side
of DE away from A (Heath, vol. 1, p. 264). Our I.11's construction uses it too
to put its perpendicular on a named side, which Euclid's I.11 does not ask.
-/

namespace Elements.BookI

open Tacit

/-- On a given finite straight line to construct an equilateral triangle. -/
theorem Prop1 (A B : Point) (hAB : A ≠ B) :
    ∃ C : Point, Equilateral A B C := by
  obtain ⟨C, hC, -⟩ := construction A B hAB A
  exact ⟨C, hC⟩
where
  /-- I.1's construction and proof, choosing P's side when P is off AB. -/
  construction (A B : Point) (hAB : A ≠ B) (P : Point) :
      ∃ C : Point, Equilateral A B C ∧ (¬ Collinear A B P → SameSideOf C P A B) := by
    -- Let AB be the given finite straight line.
    -- Thus it is required to construct an equilateral triangle on the straight line AB.
    -- With centre A and distance AB let the circle BCD be described; [Post. 3]
    obtain ⟨BCD, hA_BCD, hB_BCD⟩ := Postulate3 A B hAB
    -- again, with centre B and distance BA let the circle ACE be described; [Post. 3]
    obtain ⟨ACE, hB_ACE, hA_ACE⟩ := Postulate3 B A hAB.symm
    -- and from the point C, in which the circles cut one another, to the points A, B let the
    -- straight lines CA, CB be joined. [Post. 1]
    /- Euclid never says why the circles cut one another. Each passes through the
       other's centre, and a centre lies inside its circle, so they must cross
       (System E, Intersection 5). They cross on both sides of AB, so C may
       be taken on whichever side we please: on P's side, when P is off AB
       (System E, Intersections 8). The Postulate 1 inside draws AB, to name the side.
       Then CA and CB are joined by Postulate 1, as Euclid joins them: C is neither A
       nor B, for each is the centre of a circle C lies on. -/
    have hmeet := circles_meet hB_BCD (centre_inside hA_BCD) (centre_inside hB_ACE) hA_ACE
    obtain ⟨C, hC_BCD, hC_ACE, hside⟩ : ∃ C : Point, OnCircle C BCD ∧ OnCircle C ACE ∧
        (¬ Collinear A B P → SameSideOf C P A B) := by
      by_cases hP : Collinear A B P
      · obtain ⟨C, -, -, hC_BCD, hC_ACE, -⟩ := hmeet
        exact ⟨C, hC_BCD, hC_ACE, fun h => absurd hP h⟩
      · obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B hAB
        obtain ⟨C, hC_BCD, hC_ACE, hCP⟩ :=
          circles_meet_same_side hmeet hA_BCD hB_ACE hA_AB hB_AB (Triangle.off_line hP hA_AB hB_AB)
        exact ⟨C, hC_BCD, hC_ACE, fun _ => SameSideOf.of_line hAB hA_AB hB_AB hCP⟩
    obtain ⟨CA, hC_CA, hA_CA⟩ := Postulate1 C A (ne_of_centre_of_on hA_BCD hC_BCD)
    obtain ⟨CB, hC_CB, hB_CB⟩ := Postulate1 C B (ne_of_centre_of_on hB_ACE hC_ACE)
    -- Now, since the point A is the centre of the circle CDB,
    -- AC is equal to AB. [Def. 15]
    have hAC : ‖A C‖ = ‖A B‖ := Definition15 hA_BCD hC_BCD hB_BCD
    -- Again, since the point B is the centre of the circle CAE,
    -- BC is equal to BA. [Def. 15]
    have hBC : ‖B C‖ = ‖B A‖ := Definition15 hB_ACE hC_ACE hA_ACE
    -- But CA was also proved equal to AB;
    have hCA : ‖C A‖ = ‖A B‖ := (len_symm C A).trans hAC
    -- therefore each of the straight lines CA, CB is equal to AB.
    have hCB : ‖C B‖ = ‖A B‖ := (len_symm C B).trans (hBC.trans (len_symm B A))
    -- And things which are equal to the same thing are also equal to one another; [C. N. 1]
    -- therefore CA is also equal to CB.
    have hCA_CB : ‖C A‖ = ‖C B‖ := CommonNotion1 hCA hCB
    -- Therefore the three straight lines CA, AB, BC are equal to one another.
    have hAB_BC : ‖A B‖ = ‖B C‖ := (hBC.trans (len_symm B A)).symm
    have hBC_CA : ‖B C‖ = ‖C A‖ := (len_symm B C).trans (hCA_CB.symm)
    -- Therefore the triangle ABC is equilateral; and it has been constructed on the given finite
    -- straight line AB.
    have hlines : CA ≠ CB := by
      intro heq
      have hB_CA : OnLine B CA := heq ▸ hB_CB
      have hne : ‖A B‖ ≠ 0 := len_ne_zero hAB
      have hCA' : C ≠ A := ne_of_centre_of_on hA_BCD hC_BCD
      have hCB' : C ≠ B := ne_of_centre_of_on hB_ACE hC_ACE
      have hBC' : ‖B C‖ = ‖A B‖ := hAB_BC.symm
      rcases between_cases hAB hCB'.symm hCA'.symm hA_CA hB_CA hC_CA with h | h | h
      · have hs := len_add_of_between h
        rw [hBC', hAC] at hs
        exact Magnitude.add_self_ne hne hs
      · have hs := len_add_of_between h
        rw [len_symm B A, hAC, hBC'] at hs
        exact Magnitude.add_self_ne hne hs
      · have hs := len_add_of_between h
        rw [hAC, hCB] at hs
        exact Magnitude.add_self_ne hne hs
    have htriangle : Triangle A B C := by
      rintro ⟨L, hA_L, hB_L, hC_L⟩
      exact hlines ((line_unique (ne_of_centre_of_on hA_BCD hC_BCD)
        hC_CA hA_CA hC_L hA_L).trans
        (line_unique (ne_of_centre_of_on hB_ACE hC_ACE) hC_CB hB_CB hC_L hB_L).symm)
    exact ⟨C, ⟨htriangle, hAB_BC, hBC_CA⟩, hside⟩
    -- (Being) what it was required to do.

end Elements.BookI
