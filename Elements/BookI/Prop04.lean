import Elements.Figure.Basics

/-!
# Book I, Proposition 4

Euclid's text, in Heath's translation: [`heath/I/04.md`](../../heath/I/04.md).
Each of his sentences is a `--` comment, followed by the Lean that carries it out.

The triangle ABC is applied to DEF by the rule of superposition (`Tacit.superposition`): A on
D and B on E, because AB is equal to DE, on F's side of DE. The rule gives no point: to prove
an equality of the given figure, it lets the proof suppose the corner where C comes down,
called C′ here, with the sides, the angles and the area of ABC kept. Euclid's coincidences
are then proved of any such C′: AC falls along DF because the angles at A and D are equal
(one ray for one angle), and C′ is F because AC is equal to DF (one point at one distance
on a ray). Common Notion 4 carries the kept base, angles and area over to DEF; the rule is
applied once for each of the four things concluded. The rule keeps the triangle's area,
as it keeps its sides and angles: Euclid still calls the moved figure "the whole triangle
ABC" (Heath, vol. 1, p. 248).
-/

namespace Elements.BookI

open Tacit

/-- If two triangles have the two sides equal to two sides respectively, and have the angles
contained by the equal straight lines equal, they will also have the base equal to the base, the
triangle will be equal to the triangle, and the remaining angles will be equal to the remaining
angles respectively, namely those which the equal sides subtend. -/
theorem Prop4 {A B C D E F : Point} (hABC : Triangle A B C) (hDEF : Triangle D E F)
    (hAB : ‖A B‖ = ‖D E‖) (hAC : ‖A C‖ = ‖D F‖) (hA : ∠ B A C = ∠ E D F) :
    ‖B C‖ = ‖E F‖ ∧ △ A B C = △ D E F ∧ ∠ A B C = ∠ D E F ∧ ∠ A C B = ∠ D F E := by
  -- Let ABC, DEF be two triangles having the two sides AB, AC equal to the two sides DE, DF
  -- respectively, namely AB to DE and AC to DF, and the angle BAC equal to the angle EDF.
  have hAB' : A ≠ B := hABC.ne₁₂
  have hBC' : B ≠ C := hABC.ne₂₃
  have hDE : D ≠ E := hDEF.ne₁₂
  have hDF : D ≠ F := hDEF.ne₁₃
  have hEF : E ≠ F := hDEF.ne₂₃
  -- I say that the base BC is also equal to the base EF, the triangle ABC will be equal to the
  -- triangle DEF, and the remaining angles will be equal to the remaining angles respectively,
  -- namely those which the equal sides subtend, that is, the angle ABC to the angle DEF, and
  -- the angle ACB to the angle DFE.
  -- For, if the triangle ABC be applied to the triangle DEF,
  /- Euclid lays the triangle along the side DE of DEF, on the side where F is:
     `Triangle.side_line` gives the straight line DE with F off it. -/
  obtain ⟨DE, hD_DE, hE_DE, hF_DE⟩ := hDEF.side_line
  -- and if the point A be placed on the point D
  -- and the straight line AB on DE,
  -- then the point B will also coincide with E, because AB is equal to DE.
  /- The rule of superposition: DE is equal to AB, DF to AC, and the angle EDF to the angle BAC,
     so we may act as though the triangle ABC had been applied to the triangle DEF, A on D and B
     on E, on F's side of DE, with C at some C′, its sides, angles and area kept. What follows
     holds of any such C′. -/
  have hFD : ‖F D‖ = ‖C A‖ := (len_symm F D).trans (hAC.symm.trans (len_symm A C))
  -- Again, AB coinciding with DE,
  -- the straight line AC will also coincide with DF, because the angle BAC is equal to the
  -- angle EDF;
  /- On F's side of DE only one ray from D makes the angle EDF with DE (`onRay_of_angle_eq`
     in Book Zero), so C′ lies on the ray from D through F. -/
  have on_ray : ∀ C' : Point, SameSide C' F DE → ∠ E D C' = ∠ B A C → OnRay C' D F :=
    fun C' hC'F hEDC' =>
      onRay_of_angle_eq (SameSideOf.of_line hDE hD_DE hE_DE hC'F) (hEDC'.trans hA)
  -- hence the point C will also coincide with the point F, because AC is again equal to DF.
  have coincide : ∀ C' : Point, SameSide C' F DE → ‖C' D‖ = ‖C A‖ → ∠ E D C' = ∠ B A C →
      C' = F := by
    intro C' hC'F hC'D hEDC'
    have hDC'_DF : ‖D C'‖ = ‖D F‖ :=
      ((len_symm D C').trans hC'D).trans ((len_symm C A).trans hAC)
    exact OnRay.eq_of_len_eq (on_ray C' hC'F hEDC') hDC'_DF
  -- But B also coincided with E;
  -- hence the base BC will coincide with the base EF.
  -- [For if, when B coincides with E and C with F, the base BC does not coincide with the base
  -- EF, two straight lines will enclose a space: which is impossible.
  /- Heiberg brackets this passage as an early scholium. Our proof has no need of it: a
     finite straight line is fixed by its ends, so once C′ is F, the base EC′ laid down
     is EF. -/
  -- Therefore the base BC will coincide with EF] and will be equal to it. [C.N. 4]
  have hBC : ‖B C‖ = ‖E F‖ :=
    superposition hABC hD_DE hE_DE hF_DE hAB.symm hFD (Or.inl hA.symm)
      fun C' hC'F hEC' hC'D hEDC' _ _ _ =>
        hEC'.symm.trans (CommonNotion4 rfl (coincide C' hC'F hC'D hEDC'))
  -- Thus the whole triangle ABC will coincide with the whole triangle DEF, and will be equal to it.
  /- The rule keeps the triangle's area, as it keeps its sides and angles:
     Euclid still calls the moved figure "the whole triangle ABC" (Heath, vol. 1,
     p. 248). C′ is F, so the triangle laid down is DEF. -/

  /- Common Notion 4: the triangle laid down, DEC′, is DEF; the kept area then gives
     ABC equal to DEF. -/
  have hABC_DEF : △ A B C = △ D E F :=
    superposition hABC hD_DE hE_DE hF_DE hAB.symm hFD (Or.inl hA.symm)
      fun C' hC'F _ hC'D hEDC' _ _ harea =>
        harea.trans (CommonNotion4.triangle rfl rfl (coincide C' hC'F hC'D hEDC'))
  -- And the remaining angles will also coincide with the remaining angles and will be equal to
  -- them,
  -- the angle ABC to the angle DEF,
  have hB : ∠ A B C = ∠ D E F :=
    superposition hABC hD_DE hE_DE hF_DE hAB.symm hFD (Or.inl hA.symm)
      fun C' hC'F _ hC'D hEDC' _ hC'ED _ =>
        (angle_symm hAB' hBC'.symm).trans <|
        hC'ED.symm.trans <|
        (CommonNotion4.angle (coincide C' hC'F hC'D hEDC') rfl rfl).trans (angle_symm hEF.symm hDE)
  -- and the angle ACB to the angle DFE.
  have hC : ∠ A C B = ∠ D F E :=
    superposition hABC hD_DE hE_DE hF_DE hAB.symm hFD (Or.inl hA.symm)
      fun C' hC'F _ hC'D hEDC' hDC'E _ _ =>
        hDC'E.symm.trans (CommonNotion4.angle rfl (coincide C' hC'F hC'D hEDC') rfl)
  -- Therefore etc.
  exact ⟨hBC, hABC_DEF, hB, hC⟩
  -- (Being) what it was required to prove.

end Elements.BookI
