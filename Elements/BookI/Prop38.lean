import Elements.Figure.Basics
import Elements.BookI.Prop31
import Elements.BookI.Prop34
import Elements.BookI.Prop36
import Elements.BookI.HelpersParallels

/-!
# Book I, Proposition 38

Euclid's text, in Heath's translation: [`heath/I/38.md`](../../heath/I/38.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

"In the same parallels BF, AD": two parallel straight lines, one through the
vertices A and D, the other through the bases BC and EF. The two vertices
may be one point, as when I.42 cites this for the triangles ABE and AEC. So
under "let AD be produced in both directions to G, H", "AD" is the whole parallel
through the vertices. When they are two points, Postulate 2 produces AD both ways and
G and H lie on the productions; when they are one, G and H are taken on it directly.
-/

namespace Elements.BookI

open Tacit

/-- Triangles which are on equal bases and in the same parallels are equal to one another. -/
theorem Prop38 {A B C D E F : Point} (hABC : Triangle A B C) (hDEF : Triangle D E F)
    (hbase : ‖B C‖ = ‖E F‖)
    (hpar : ∃ L M : Line, Parallel L M ∧ OnLine A L ∧ OnLine D L ∧
      OnLine B M ∧ OnLine C M ∧ OnLine E M ∧ OnLine F M) :
    △ A B C = △ D E F := by
  -- Let ABC, DEF be triangles on equal bases BC, EF and in the same parallels BF, AD;
  obtain ⟨AD, BF, hAD_BF, hA, hD, hB, hC, hE, hF⟩ := hpar
  -- I say that the triangle ABC is equal to the triangle DEF.
  /- When A and D are apart, orienting BC and EF along AD puts G beyond A from D and H beyond
     D from A. When A and D coincide (as when I.42 cites this), there is no segment AD to
     produce and the parallels meet the whole straight line AD directly. -/
  have core : ∀ {B C E F : Point}, Triangle A B C → Triangle D E F → ‖B C‖ = ‖E F‖ →
      OnLine B BF → OnLine C BF → OnLine E BF → OnLine F BF →
      (A ≠ D → (∃ X : Point, Between A X C ∧ Between B X D) ∧
        (∃ Y : Point, Between A Y F ∧ Between E Y D)) →
      △ A B C = △ D E F := by
    intro B C E F hABC hDEF hbase hB hC hE hF horient
  -- For let AD be produced in both directions to G, H; through B let BG be drawn parallel to
  -- CA, [I. 31] and through F let FH be drawn parallel to DE.
    /- When A ≠ D, Postulate 2 produces AD beyond A to G₀ and beyond D to H₀, I.31 draws BG
       parallel to CA and FH parallel to DE, and I.30 (`Prop30.meet_onRay`) constructs G and H
       on those produced rays (`Between D A G` and `Between A D H`). When A = D, I.31 and
       `Prop30.meet` find G and H on the whole parallel AD directly. -/
    obtain ⟨CA, hC_CA, hA_CA, hB_CA⟩ := hABC.cab.side_line
    obtain ⟨BG, hB_BG, hBG_CA⟩ := Prop31.line hB_CA
    obtain ⟨DE, hD_DE, hE_DE, hF_DE⟩ := hDEF.side_line
    obtain ⟨FH, hF_FH, hFH_DE⟩ := Prop31.line hF_DE
    obtain ⟨G, hG, hG_BG, H, hH, hH_FH⟩ :
        ∃ G : Point, OnLine G AD ∧ OnLine G BG ∧ ∃ H : Point, OnLine H AD ∧ OnLine H FH := by
      by_cases hAD' : A = D
      · have hAD_CA : AD ≠ CA := fun e => hAD_BF.not_onLine (e ▸ hC_CA) hC
        have hAD_DE : AD ≠ DE := fun e => hAD_BF.not_onLine (e ▸ hE_DE) hE
        obtain ⟨G, hG, hG_BG⟩ := Prop30.meet hBG_CA hA_CA hA hAD_CA
        obtain ⟨H, hH, hH_FH⟩ := Prop30.meet hFH_DE hD_DE hD hAD_DE
        exact ⟨G, hG, hG_BG, H, hH, hH_FH⟩
      · obtain ⟨⟨X, hAXC, hBXD⟩, ⟨Y, hAYF, hEYD⟩⟩ := horient hAD'
        obtain ⟨G₀, -, hDAG₀, -⟩ := Postulate2 hD hA (Ne.symm hAD') []
        obtain ⟨H₀, -, hADH₀, -⟩ := Postulate2 hA hD hAD' []
        have hD_CA : ¬ OnLine D CA := fun hD_CA =>
          hAD_BF.not_onLine (line_unique hAD' hA hD hA_CA hD_CA ▸ hC_CA) hC
        have hG₀_CA : ¬ OnLine G₀ CA := fun hG₀_CA =>
          hD_CA (on_line_of_between (between_symm hDAG₀) hG₀_CA hA_CA)
        have hBG₀_CA : SameSide B G₀ CA :=
          same_side_of_opposite_sides
            ⟨hD_CA, hB_CA, pasch3 (between_symm hBXD) (on_line_of_between_ends hAXC hA_CA hC_CA)⟩
            ⟨hD_CA, hG₀_CA, pasch3 hDAG₀ hA_CA⟩
        obtain ⟨G, hG_BG, hG_ray⟩ := Prop30.meet_onRay hBG_CA hB_BG hA_CA hBG₀_CA
        have hDAG : Between D A G := hG_ray.between hDAG₀
        have hA_DE : ¬ OnLine A DE := fun hA_DE =>
          hAD_BF.not_onLine (line_unique hAD' hA hD hA_DE hD_DE ▸ hE_DE) hE
        have hH₀_DE : ¬ OnLine H₀ DE := fun hH₀_DE =>
          hA_DE (on_line_of_between (between_symm hADH₀) hH₀_DE hD_DE)
        have hFH₀_DE : SameSide F H₀ DE :=
          same_side_of_opposite_sides
            ⟨hA_DE, hF_DE, pasch3 hAYF (on_line_of_between_ends hEYD hE_DE hD_DE)⟩
            ⟨hA_DE, hH₀_DE, pasch3 hADH₀ hD_DE⟩
        obtain ⟨H, hH_FH, hH_ray⟩ := Prop30.meet_onRay hFH_DE hF_FH hD_DE hFH₀_DE
        have hADH : Between A D H := hH_ray.between hADH₀
        exact ⟨G, on_line_of_between hDAG hD hA, hG_BG, H, on_line_of_between hADH hA hD, hH_FH⟩
  -- Then each of the figures GBCA, DEFH is a parallelogram; and GBCA is equal to DEFH; for
  -- they are on equal bases BC, EF and in the same parallels BF, GH. [I. 36]
    have hGBCA : Parallelogram G B C A :=
      Parallelogram.of_lines hBG_CA hAD_BF.symm hG_BG hB_BG hC_CA hA_CA hB hC hA hG
    have hDEFH : Parallelogram D E F H :=
      Parallelogram.of_lines hFH_DE.symm hAD_BF.symm hD_DE hE_DE hF_FH hH_FH hE hF hH hD
    have h36 : quadArea G B C A = quadArea D E F H :=
      Prop36 hGBCA hDEFH hbase ⟨AD, hG, hA, hD, hH⟩ ⟨BF, hB, hC, hE, hF⟩
  -- Moreover the triangle ABC is half of the parallelogram GBCA; for the diameter AB bisects
  -- it. [I. 34]
    have h₁ : quadArea G B C A = △ A B C + △ A B C := by
      rw [← hGBCA.quadArea_rotate, area_bca A B C]
      exact Prop34.bisect hGBCA.rotate
  -- And the triangle FED is half of the parallelogram DEFH; for the diameter DF bisects
  -- it. [I. 34]
    have h₂ : quadArea D E F H = △ F E D + △ F E D := by
      rw [area_cba F E D]
      exact Prop34.bisect hDEFH
  -- [But the halves of equal things are equal to one another.]
    have heq : △ A B C = △ F E D := Magnitude.eq_of_add_self_eq (h₁.symm.trans (h36.trans h₂))
  -- Therefore the triangle ABC is equal to the triangle DEF.
    rw [heq, area_cba F E D]
  by_cases hAD' : A = D
  · exact core hABC hDEF hbase hB hC hE hF (fun h => absurd hAD' h)
  · rcases (AreParallel.of_parallel hAD' hABC.ne₂₃ hA hD hB hC hAD_BF).cross_or with hBC | ⟨X, hAXB, hDXC⟩
    · rcases (AreParallel.of_parallel hAD' hDEF.ne₂₃ hA hD hE hF hAD_BF).cross_or with hEF | ⟨Y, hAYE, hDYF⟩
      · exact core hABC hDEF hbase hB hC hE hF (fun _ => ⟨hBC, hEF⟩)
      · rw [area_acb D E F]
        exact core hABC hDEF.acb (hbase.trans (len_symm E F)) hB hC hF hE
          (fun _ => ⟨hBC, ⟨Y, hAYE, between_symm hDYF⟩⟩)
    · rw [area_acb A B C]
      rcases (AreParallel.of_parallel hAD' hDEF.ne₂₃ hA hD hE hF hAD_BF).cross_or with hEF | ⟨Y, hAYE, hDYF⟩
      · exact core hABC.acb hDEF ((len_symm C B).trans hbase) hC hB hE hF
          (fun _ => ⟨⟨X, hAXB, between_symm hDXC⟩, hEF⟩)
      · rw [area_acb D E F]
        exact core hABC.acb hDEF.acb ((len_symm C B).trans (hbase.trans (len_symm E F))) hC hB hF hE
          (fun _ => ⟨⟨X, hAXB, between_symm hDXC⟩, ⟨Y, hAYE, between_symm hDYF⟩⟩)
  -- Therefore etc.
  -- Q. E. D.

end Elements.BookI
