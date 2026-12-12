import Elements.Figure.Basics
import Elements.BookI.Prop31
import Elements.BookI.Prop37
import Elements.BookI.HelpersParallels

/-!
# Book I, Proposition 39

Euclid's text, in Heath's translation: [`heath/I/39.md`](../../heath/I/39.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

`Prop39` allows the vertices A and D to be one point; I.31 then draws the parallel
through it. The companion `Prop39.special` keeps them apart, as Euclid's "let AD be
joined" needs.
-/

namespace Elements.BookI

open Tacit

/-- Equal triangles which are on the same base and on the same side are also in the same parallels. -/
theorem Prop39 {A B C D : Point} {L : Line} (hABC : Triangle A B C)
    (hDBC : Triangle D B C) (hB : OnLine B L) (hC : OnLine C L)
    (heq : △ A B C = △ D B C) (hside : SameSide A D L) :
    ∃ M : Line, Parallel M L ∧ OnLine A M ∧ OnLine D M := by
  -- Let ABC, DBC be equal triangles which are on the same base BC and on the same side of it;
  -- [I say that they are also in the same parallels.]
  -- And [For] let AD be joined;
  /- If A and D are one point, I.31 draws the required parallel through it. -/
  by_cases hAD : A = D
  · obtain ⟨M, hA_M, hML⟩ := Prop31.line (hABC.bca.off_line hB hC)
    exact ⟨M, hML, hA_M, hAD ▸ hA_M⟩
  · /- Postulate 1 joins the distinct vertices A and D; that AD is parallel to L
       remains to be proved. -/
    obtain ⟨AD, hA_AD, hD_AD⟩ := Postulate1 A D hAD
    -- I say that AD is parallel to BC.
    have hpar : Parallel AD L := by
      -- For, if not, let AE be drawn through the point A parallel to the straight line BC, [I. 31]
      refine Classical.byContradiction fun hnot => ?_
      /- The parallel through A is the straight line K (`Prop31.line`), which Euclid
         calls AE once E has been found. -/
      obtain ⟨K, hA_K, hKBC⟩ := Prop31.line (hABC.bca.off_line hB hC)
      -- and let EC be joined.
      /- E is where the parallel meets the ray BD (`Prop30.meet_onRay`). E is off L,
         so it is not C, and Postulate 1 joins EC. -/
      obtain ⟨E, hE_K, hray⟩ := Prop30.meet_onRay hKBC hA_K hB hside
      have hE_BC : ¬ OnLine E L := hKBC.not_onLine hE_K
      have hEC : E ≠ C := fun e => hE_BC (e ▸ hC)
      obtain ⟨EC, hE_EC, hC_EC⟩ := Postulate1 E C hEC
      have hEBC : Triangle E B C := (Triangle.of_line hE_EC hC_EC hEC fun hB_EC =>
        hE_BC (line_unique hABC.ne₂₃ hB_EC hC_EC hB hC ▸ hE_EC)).acb
      -- Therefore the triangle ABC is equal to the triangle EBC; for it is on the same base BC
      -- with it and in the same parallels. [I. 37]
      have h37 : △ A B C = △ E B C :=
        Prop37 hABC hEBC ⟨K, L, hKBC, hA_K, hE_K, hB, hC⟩
      -- But ABC is equal to DBC; therefore DBC is also equal to EBC, [C. N. 1] the greater to the
      -- less: which is impossible.
      have h1 : △ D B C = △ E B C := CommonNotion1 heq.symm h37.symm
      /- Being on the ray BD with equal triangle EBC, E coincides with D (`OnRay.eq_of_area_eq`),
         making AD the parallel K: a contradiction. -/
      have hAD_K : AD = K :=
        line_unique hAD hA_AD hD_AD hA_K ((OnRay.eq_of_area_eq hDBC hray h1.symm) ▸ hE_K)
      exact hnot (hAD_K ▸ hKBC)
    -- Therefore AE is not parallel to BC.
    -- Similarly we can prove that neither is any other straight line except AD; therefore AD is
    -- parallel to BC.
    /- The contradiction excludes a proposed parallel meeting BD away from D,
       and discharges the supposition that AD is not parallel to L. -/
    -- Therefore etc.
    exact ⟨AD, hpar, hA_AD, hD_AD⟩


/-- **I.39, special** (companion of I.39). Equal triangles ABC, DBC on the same base
and side have AD parallel to BC when A and D are distinct. This is Euclid's worked
configuration, derived from `Prop39`, which also allows one vertex. -/
theorem Prop39.special {A B C D : Point} (hABC : Triangle A B C) (hDBC : Triangle D B C)
    (heq : △ A B C = △ D B C) (hside : SameSideOf A D B C) (hAD : A ≠ D) :
    AreParallel A D B C := by
  obtain ⟨BC, hB, hC⟩ := Postulate1 B C hABC.ne₂₃
  obtain ⟨M, hM, hA_M, hD_M⟩ := Prop39 hABC hDBC hB hC heq (hside.sameSide hB hC)
  exact AreParallel.of_parallel hAD hABC.ne₂₃ hA_M hD_M hB hC hM

end Elements.BookI
