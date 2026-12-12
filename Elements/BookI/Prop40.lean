import Elements.Figure.Basics
import Elements.BookI.Prop31
import Elements.BookI.Prop38
import Elements.BookI.HelpersParallels

/-!
# Book I, Proposition 40

Euclid's text, in Heath's translation: [`heath/I/40.md`](../../heath/I/40.md).
Here "Euclid" names the text Heath prints, which Heiberg showed to be an interpolation.
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

`Prop40` takes equal bases anywhere on one straight line, with either order of their
ends, and allows the vertices to coincide. Its reductio compares the second triangle
with the one on the parallel through A. `Prop40.join` names AD when the vertices are
distinct; `Prop40.special` keeps Euclid's bases BC, CE end to end.
-/

namespace Elements.BookI

open Tacit

/-- Equal triangles which are on equal bases and on the same side are also in the same parallels. -/
theorem Prop40 {A B C D E F : Point} {L : Line} (hABC : Triangle A B C)
    (hDEF : Triangle D E F) (hB : OnLine B L) (hC : OnLine C L) (hE : OnLine E L)
    (hF : OnLine F L) (hbase : ‖B C‖ = ‖E F‖) (heq : △ A B C = △ D E F)
    (hside : SameSide A D L) :
    ∃ M : Line, Parallel M L ∧ OnLine A M ∧ OnLine D M := by
  -- Let ABC, CDE be equal triangles on equal bases BC, CE and on the same side.
  /- The second triangle is DEF, and the bases BC and EF lie anywhere on L. -/
  have hA_L : ¬ OnLine A L := hABC.bca.off_line hB hC
  -- I say that they are also in the same parallels.
  -- For let AD be joined;
  /- If A and D coincide, I.31 gives their common parallel. Otherwise Postulate 1
     joins them, as in Euclid's figure. -/
  by_cases hAD : A = D
  · obtain ⟨M, hA_M, hML⟩ := Prop31.line hA_L
    exact ⟨M, hML, hA_M, hAD ▸ hA_M⟩
  · obtain ⟨AD, hA_AD, hD_AD⟩ := Postulate1 A D hAD
    -- I say that AD is parallel to BE.
    have hpar : Parallel AD L := by
      -- For, if not, let AF be drawn through A parallel to BE [I. 31], and let FE be joined.
      /- K is the parallel through A (`Prop31.line`), and G (Euclid's F) is where it meets the
         ray ED (`Prop30.meet_onRay`, I.30). The base line L gives the triangle GEF. GF
         (Euclid's FE) is joined by Postulate 1 in `OnRay.eq_of_area_eq` below. -/
      refine Classical.byContradiction fun hnot => ?_
      obtain ⟨K, hA_K, hKL⟩ := Prop31.line hA_L
      obtain ⟨G, hG_K, hray⟩ := Prop30.meet_onRay hKL hA_K hE hside
      have hGEF : Triangle G E F := (hKL.symm.triangle hE hF hDEF.ne₂₃ hG_K).cab
      -- Therefore the triangle ABC is equal to the triangle FCE; for they are on equal bases BC,
      -- CE and in the same parallels BE, AF. [I. 38]
      have h38 : △ A B C = △ G E F :=
        Prop38 hABC hGEF hbase ⟨K, L, hKL, hA_K, hG_K, hB, hC, hE, hF⟩
      -- But the triangle ABC is equal to the triangle DCE; therefore the triangle DCE is also
      -- equal to the triangle FCE, [C. N. 1] the greater to the less: which is impossible.
      have h1 : △ D E F = △ G E F := CommonNotion1 heq.symm h38.symm
      /- Being on the ray ED with equal triangle GEF, G coincides with D (`OnRay.eq_of_area_eq`),
         making AD the parallel K: a contradiction. -/
      have hAD_K : AD = K :=
        line_unique hAD hA_AD hD_AD hA_K ((OnRay.eq_of_area_eq hDEF hray h1.symm) ▸ hG_K)
      exact hnot (hAD_K ▸ hKL)
    -- Therefore AF is not parallel to BE.
    -- Similarly we can prove that neither is any other straight line except AD; therefore AD is
    -- parallel to BE.
    -- Therefore etc.
    -- Q. E. D.]
    exact ⟨AD, hpar, hA_AD, hD_AD⟩

/-- **I.40, the join** (companion of I.40). Under the hypotheses of `Prop40`, when
the vertices A and D are two points, the straight line AD joining them is parallel to the
base BC: Euclid's "AD is parallel to BE". -/
theorem Prop40.join {A B C D E F : Point} {L : Line} (hABC : Triangle A B C)
    (hDEF : Triangle D E F) (hB : OnLine B L) (hC : OnLine C L) (hE : OnLine E L)
    (hF : OnLine F L) (hbase : ‖B C‖ = ‖E F‖) (heq : △ A B C = △ D E F)
    (hside : SameSide A D L) (hAD : A ≠ D) :
    AreParallel A D B C := by
  /- "For let AD be joined": the general statement puts A and D on one
     parallel M to L, and the two distinct vertices determine that straight line. -/
  obtain ⟨M, hM, hA_M, hD_M⟩ :=
    Prop40 hABC hDEF hB hC hE hF hbase heq hside
  /- "therefore AD is parallel to BE": the distinct points A and D name M,
     and the distinct ends B and C of the first base name L. -/
  exact AreParallel.of_parallel hAD hABC.ne₂₃ hA_M hD_M hB hC hM

/-- **I.40, special** (companion of I.40). Euclid's worked configuration, with the bases BC, CE
end to end, derived from `Prop40`, whose bases may lie anywhere on one straight line.
The second triangle, CDE, is the triangle DCE on the base CE, and L is the straight line BE. -/
theorem Prop40.special {A B C D E : Point} (hABC : Triangle A B C) (hCDE : Triangle C D E)
    (hBCE : Between B C E) (hbase : ‖B C‖ = ‖C E‖) (heq : △ A B C = △ C D E)
    (hside : SameSideOf A D B E) (hAD : A ≠ D) :
    AreParallel A D B E := by
  have hBE : B ≠ E := ne_of_between_ends hBCE
  obtain ⟨BE, hB, hE⟩ := Postulate1 B E hBE
  have hC : OnLine C BE := on_line_of_between_ends hBCE hB hE
  obtain ⟨M, hM, hA_M, hD_M⟩ :=
    Prop40 hABC hCDE.bac hB hC hC hE hbase (heq.trans (area_bac C D E))
      (hside.sameSide hB hE)
  exact AreParallel.of_parallel hAD hBE hA_M hD_M hB hE hM

end Elements.BookI
