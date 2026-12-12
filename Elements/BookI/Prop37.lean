import Elements.Figure.Basics
import Elements.BookI.Prop31
import Elements.BookI.Prop34
import Elements.BookI.Prop35
import Elements.BookI.HelpersParallels

/-!
# Book I, Proposition 37

Euclid's text, in Heath's translation: [`heath/I/37.md`](../../heath/I/37.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

"In the same parallels AD, BC": two parallel straight lines, one through the
vertices A and D, the other through the base BC, as in I.38. The two vertices
may be one point, and then the two triangles are one, which the Lean says first.
Otherwise E and F are taken where the parallels through B and C meet the whole
straight line AD.
-/

namespace Elements.BookI

open Tacit

/-- Triangles which are on the same base and in the same parallels are equal to one another. -/
theorem Prop37 {A B C D : Point} (hABC : Triangle A B C) (hDBC : Triangle D B C)
    (hpar : ∃ L M : Line, Parallel L M ∧ OnLine A L ∧ OnLine D L ∧ OnLine B M ∧ OnLine C M) :
    △ A B C = △ D B C := by
  -- Let ABC, DBC be triangles on the same base BC and in the same parallels AD, BC;
  obtain ⟨AD, BC, hAD_BC, hA, hD, hB, hC⟩ := hpar
  -- I say that the triangle ABC is equal to the triangle DBC.
  /- Euclid's figure has the vertices A and D apart, ordered with the base BC so that
     the diagonals AC and BD cross. When A and D coincide, the two triangles are one.
     When AD runs opposite to BC, exchanging A and D restores Euclid's orientation. -/
  by_cases hAD' : A = D
  · rw [hAD']
  have main : ∀ {A D : Point}, Triangle A B C → Triangle D B C →
      OnLine A AD → OnLine D AD → A ≠ D →
      (∃ X : Point, Between A X C ∧ Between B X D) → △ A B C = △ D B C := by
    intro A D hABC hDBC hA hD hAD' ⟨X, hAXC, hBXD⟩
  -- Let AD be produced in both directions to E, F; through B let BE be drawn parallel to
  -- CA, [I. 31] and through C let CF be drawn parallel to BD. [I. 31]
    /- Postulate 2 produces AD beyond A to E₀ and beyond D to F₀. I.31 draws BE parallel to
       CA and CF parallel to BD, and I.30 (`Prop30.meet_onRay`) meets the produced rays AE₀
       and DF₀ at E and F, proving `Between D A E` and `Between A D F` for the named points. -/
    obtain ⟨E₀, -, hDAE₀, -⟩ := Postulate2 hD hA hAD'.symm []
    obtain ⟨F₀, -, hADF₀, -⟩ := Postulate2 hA hD hAD' []
    obtain ⟨CA, hC_CA, hA_CA, hB_CA⟩ := hABC.cab.side_line
    have hD_CA : ¬ OnLine D CA := fun hD_CA =>
      hAD_BC.not_onLine (line_unique hAD' hA hD hA_CA hD_CA ▸ hC_CA) hC
    have hX_CA : OnLine X CA := on_line_of_between_ends hAXC hA_CA hC_CA
    have hE₀_CA : ¬ OnLine E₀ CA := fun hE₀_CA =>
      hD_CA (on_line_of_between (between_symm hDAE₀) hE₀_CA hA_CA)
    have hBE₀_CA : SameSide B E₀ CA :=
      same_side_of_opposite_sides ⟨hD_CA, hB_CA, pasch3 (between_symm hBXD) hX_CA⟩
        ⟨hD_CA, hE₀_CA, pasch3 hDAE₀ hA_CA⟩
    obtain ⟨BE, hB_BE, hBE_CA⟩ := Prop31.line hB_CA
    obtain ⟨E, hE_BE, hE_ray⟩ := Prop30.meet_onRay hBE_CA hB_BE hA_CA hBE₀_CA
    have hDAE : Between D A E := hE_ray.between hDAE₀
    have hE : OnLine E AD := on_line_of_between hDAE hD hA
    obtain ⟨BD, hB_BD, hD_BD, hC_BD⟩ := hDBC.bac.side_line
    have hA_BD : ¬ OnLine A BD := fun hA_BD =>
      hAD_BC.not_onLine (line_unique hAD' hA hD hA_BD hD_BD ▸ hB_BD) hB
    have hX_BD : OnLine X BD := on_line_of_between_ends hBXD hB_BD hD_BD
    have hF₀_BD : ¬ OnLine F₀ BD := fun hF₀_BD =>
      hA_BD (on_line_of_between (between_symm hADF₀) hF₀_BD hD_BD)
    have hCF₀_BD : SameSide C F₀ BD :=
      same_side_of_opposite_sides ⟨hA_BD, hC_BD, pasch3 hAXC hX_BD⟩
        ⟨hA_BD, hF₀_BD, pasch3 hADF₀ hD_BD⟩
    obtain ⟨CF, hC_CF, hCF_BD⟩ := Prop31.line hC_BD
    obtain ⟨F, hF_CF, hF_ray⟩ := Prop30.meet_onRay hCF_BD hC_CF hD_BD hCF₀_BD
    have hADF : Between A D F := hF_ray.between hADF₀
    have hF : OnLine F AD := on_line_of_between hADF hA hD
  -- Then each of the figures EBCA, DBCF is a parallelogram; and they are equal, for they are
  -- on the same base BC and in the same parallels BC, EF. [I. 35]
    have hEBCA : Parallelogram E B C A :=
      Parallelogram.of_lines hBE_CA hAD_BC.symm hE_BE hB_BE hC_CA hA_CA hB hC hA hE
    have hDBCF : Parallelogram D B C F :=
      Parallelogram.of_lines hCF_BD.symm hAD_BC.symm hD_BD hB_BD hC_CF hF_CF hB hC hF hD
    have h35 : quadArea E B C A = quadArea D B C F :=
      Prop35 hEBCA hDBCF ⟨AD, hE, hA, hD, hF⟩
  -- Moreover the triangle ABC is half of the parallelogram EBCA; for the diameter AB bisects
  -- it. [I. 34]
    have h₁ : quadArea E B C A = △ A B C + △ A B C := by
      rw [← hEBCA.quadArea_rotate, area_bca A B C]
      exact Prop34.bisect hEBCA.rotate
  -- And the triangle DBC is half of the parallelogram DBCF; for the diameter DC bisects
  -- it. [I. 34]
    have h₂ : quadArea D B C F = △ D B C + △ D B C := Prop34.bisect hDBCF
  -- [But the halves of equal things are equal to one another.]
    have heq : △ A B C = △ D B C := Magnitude.eq_of_add_self_eq (h₁.symm.trans (h35.trans h₂))
  -- Therefore the triangle ABC is equal to the triangle DBC.
    exact heq
  rcases (AreParallel.of_parallel hAD' hABC.ne₂₃ hA hD hB hC hAD_BC).cross_or with hX | ⟨X, hAXB, hDXC⟩
  · exact main hABC hDBC hA hD hAD' hX
  · exact (main hDBC hABC hD hA (Ne.symm hAD') ⟨X, hDXC, between_symm hAXB⟩).symm
  -- Therefore etc.
  -- Q. E. D.

end Elements.BookI
