import Elements.BookIII.Prop09

/-!
# Book III: what the same circle carries

Two circles with the same points (`SameCircle`) have the same centre and the same points
within. The centre: the centre of the one is equally far from three points of the other,
and so is its centre, by III.9 in the form without "within" (`Prop9.general`); a circle
has one centre. The points within: a point within the one is nearer that centre than a
point of the circle is. These lemmas come after III.9 and use that companion of it, since
nothing shows the centre of the one within the other. III.5 and III.6 as Heath combines
them (`Prop6.combined`) and III.10 come before it and use neither. III.24 and III.25's
companion `Prop25.of_circle` use them.
-/

namespace Elements

open Tacit BookIII

/-- Circles with the same points have the same centre. [III. 9, in the form without "within",
`Prop9.general`] -/
theorem SameCircle.centre {α β : Circle} {O : Point} (h : SameCircle α β) (hO : Centre O α) :
    Centre O β := by
  obtain ⟨O', hO'⟩ := exists_centre β
  obtain ⟨A, hA, -⟩ := exists_point_on_circle α []
  obtain ⟨B, hB, hBn⟩ := exists_point_on_circle α [A]
  obtain ⟨C, hC, hCn⟩ := exists_point_on_circle α [A, B]
  have hAB : A ≠ B := fun e => hBn (by simp [e])
  have hAC : A ≠ C := fun e => hCn (by simp [e])
  have hBC : B ≠ C := fun e => hCn (by simp [e])
  have hO'α : Centre O' α := Prop9.general hA hB hC hAB hBC hAC
    (Definition15 hO' ((h A).mp hA) ((h B).mp hB)) (Definition15 hO' ((h B).mp hB) ((h C).mp hC))
  exact (centre_unique hO'α hO) ▸ hO'

/-- Circles with the same points have the same points within. -/
theorem SameCircle.inside {α β : Circle} {P : Point} (h : SameCircle α β) (hP : InsideCircle P α) :
    InsideCircle P β := by
  obtain ⟨O, hO⟩ := exists_centre α
  obtain ⟨A, hA, -⟩ := exists_point_on_circle α []
  exact inside_of_len_lt (h.centre hO) ((h A).mp hA) (len_lt_of_inside hO hA hP)

end Elements
