import Elements.Figure.Basics
import Elements.BookIII.Squares
import Elements.BookIII.Prop05

/-!
# Book III, Proposition 6

Euclid's text, in Heath's translation: [`heath/III/06.md`](../../heath/III/06.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

"Touch" is Definition III.3 said at the point C (`CirclesTouchAt`): the circles meet at C,
they are two circles, and they do not cut one another at C. The statement covers contact
within and contact without alike; Euclid's figure shows contact within only (Heath,
vol. 2, p. 13).

The proof uses that the circles meet at C and are two, and does not use that they do not
cut. It is therefore a proof of Heath's combined proposition, "If the circumferences of
two circles meet at a point they cannot have the same centre", of which he says: "It makes
no difference whether the circles cut, or meet without cutting, so long as they do not
coincide altogether" (vol. 2, p. 12). After the proof that proposition is stated,
`Prop6.combined`, as III.5 and III.6 taken together, with its other form, `Prop6.coincide`.
-/

namespace Elements.BookIII

open Tacit

/-- **The straight line drawn through at random.** If O is the centre of two circles, and X
is a point of the first that is not on the second, the straight line OX meets the second
at a point Y other than X, on the same side of O: X or Y is the nearer to O. This is the
line EFG of III.5 and FEB of III.6, "one line drawn from the assumed common centre" that
meets "the circles in different points" (Heath, vol. 2, p. 13). -/
theorem Prop6.separating_ray {α β : Circle} {O X : Point}
    (hOα : Centre O α) (hOβ : Centre O β)
    (hXα : OnCircle X α) (hXβ : ¬ OnCircle X β) :
    ∃ Y : Point, OnCircle Y β ∧ (Between O X Y ∨ Between O Y X) := by
  have hOX : O ≠ X := (ne_of_centre_of_on hOα hXα).symm
  obtain ⟨L, hOL, hXL⟩ := Postulate1 O X hOX
  by_cases hin : InsideCircle X β
  · obtain ⟨Y, hY, _, hYXO⟩ := line_circle_beyond hin hXL hOL hOX
    exact ⟨Y, hY, Or.inl (between_symm hYXO)⟩
  · obtain ⟨Y, hY, _, hOYX⟩ :=
      line_circle_between (centre_inside hOβ) hOL ⟨hin, hXβ⟩ hXL
    exact ⟨Y, hY, Or.inr hOYX⟩

/-- If two circles touch one another, they will not have the same centre. -/
theorem Prop6 {C F : Point} {ABC CDE : Circle} (htouch : CirclesTouchAt ABC CDE C) :
    ¬ (Centre F ABC ∧ Centre F CDE) := by
  -- For let the two circles ABC, CDE touch one another at the point C;
  obtain ⟨hC₁, hC₂, htwo, -⟩ := htouch
  -- I say that they will not have the same centre.
  -- For, if possible, let it be F; let FC be joined, and let FEB be drawn through at random.
  rintro ⟨hF₁, hF₂⟩
  have hCF : C ≠ F := ne_of_centre_of_on hF₁ hC₁
  obtain ⟨FC, -, -⟩ := Postulate1 F C hCF.symm
  /- FC is joined [Post. 1]; the proof then uses only its ends. Euclid draws FEB "at
     random" and reads off his figure that it meets CDE at E before ABC at B, which Heath's
     admission about touching gives (vol. 2, pp. 3, 13). Ours is chosen, and needs no
     admission: the circles are two, so some point is on one of them and not on the other.
     FEB is drawn through that point, and meets the other circle at a different point
     (`Prop6.separating_ray`), so that E is on CDE and B on ABC, and one of them is the
     nearer F. In Euclid's figure CDE is the inner circle and E the nearer. -/
  obtain ⟨E, B, hE, hB, hnear⟩ : ∃ E B : Point, OnCircle E CDE ∧ OnCircle B ABC ∧
      (Between F E B ∨ Between F B E) := by
    obtain ⟨X, hX⟩ := different_iff.mp htwo
    rcases hX with ⟨hX₁, hX₂⟩ | ⟨hX₂, hX₁⟩
    · obtain ⟨Y, hY, h⟩ := Prop6.separating_ray hF₁ hF₂ hX₁ hX₂
      exact ⟨Y, X, hY, hX₁, h.symm⟩
    · obtain ⟨Y, hY, h⟩ := Prop6.separating_ray hF₂ hF₁ hX₂ hX₁
      exact ⟨X, Y, hX₂, hY, h⟩
  -- Then, since the point F is the centre of the circle ABC,
  -- FC is equal to FB.
  have hFB : ‖F C‖ = ‖F B‖ := Definition15 hF₁ hC₁ hB
  -- Again, since the point F is the centre of the circle CDE,
  -- FC is equal to FE.
  have hFE : ‖F C‖ = ‖F E‖ := Definition15 hF₂ hC₂ hE
  -- But FC was proved equal to FB;
  -- therefore FE is also equal to FB, the less to the greater: which is impossible.
  have hEB : ‖F E‖ = ‖F B‖ := CommonNotion1 hFE.symm hFB.symm
  /- Whichever of E and B is the nearer F is the less. -/
  rcases hnear with h | h
  · have hlt : ‖F E‖ < ‖F B‖ := len_lt_of_between h
    rw [hEB] at hlt
    exact lt_irrefl _ hlt
  · have hlt : ‖F B‖ < ‖F E‖ := len_lt_of_between h
    rw [← hEB] at hlt
    exact lt_irrefl _ hlt
  -- Therefore F is not the centre of the circles ABC, CDE.
  -- Therefore etc.
  -- Q. E. D.

/-- **III.5 and III.6 combined**, as Heath proposes (vol. 2, p. 12): "If the circumferences
of two circles meet at a point they cannot have the same centre." Two circles that meet at
B either cut one another there or do not, that is, touch there (Definition III.3); III.5
is the one case and III.6 the other. -/
theorem Prop6.combined {α β : Circle} {O B : Point}
    (hdiff : ¬ SameCircle α β) (hBα : OnCircle B α) (hBβ : OnCircle B β) :
    ¬ (Centre O α ∧ Centre O β) := by
  by_cases hcut : CirclesCutAt α β B
  · exact Prop5 hcut
  · exact Prop6 ⟨hBα, hBβ, hdiff, hcut⟩

/-- Heath's other form of the combined proposition (vol. 2, p. 12): "If two circles have the
same centre and one point in their circumferences common, they must coincide altogether." -/
theorem Prop6.coincide {α β : Circle} {O B : Point}
    (hOα : Centre O α) (hOβ : Centre O β)
    (hBα : OnCircle B α) (hBβ : OnCircle B β) : SameCircle α β :=
  Classical.byContradiction (fun hdiff => Prop6.combined hdiff hBα hBβ ⟨hOα, hOβ⟩)

end Elements.BookIII
