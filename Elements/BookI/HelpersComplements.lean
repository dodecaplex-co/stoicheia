import Elements.Figure.Basics
import Elements.BookI.Prop34

/-!
# Book I: Proclus' cases of I.43

This file holds I.43's two approved companions (`Prop43.apart` and `Prop43.overlap`) for Proclus'
cases where the parallelograms about the diameter stand apart or overlap, using `Triangle.area_cut_complement`
from Book Zero. It needs only I.34; `Prop43.lean` imports it, since `Prop43` states these two
cases after Euclid's figure and proves them by these companions.
-/

namespace Elements.BookI

open Tacit

/-- **I.43, the parallelograms apart** (companion of I.43). The parallelograms about the
diameter AC stand apart, as in the first of the two figures Heath gives for Proclus's cases
(vol. 1, p. 341), where "the parallelograms have no common point" and "the complements are
five-sided figures". Euclid's letters are kept, with one more: EH is the parallelogram AEKH
about A, FG the parallelogram LGCF about C, and their corners K and L lie on AC in the order
A, K, L, C. The complement on B's side of AC is the five-sided figure EBGLK, and the one on
D's side is HKLFD. Each is measured, as `quadArea` measures a four-sided figure, by the
straight lines from its first corner: EL cuts EBGLK into the four-sided EBGL and the
triangle ELK, and HF cuts HKLFD into the four-sided HKLF and the triangle HFD. The two
complements are equal. -/
theorem Prop43.apart {A B C D E F G H K L : Point} (hABCD : Parallelogram A B C D)
    (hK : Between A K L) (hL : Between K L C)
    (hE : Between A E B) (hG : Between B G C) (hF : Between C F D) (hH : Between D H A)
    (hEH : Parallelogram A E K H) (hFG : Parallelogram L G C F) :
    quadArea E B G L + △ E L K = quadArea H K L F + △ H F D := by
  have hALC : Between A L C :=
    between_symm (between_of_between_right (between_symm hL) (between_symm hK))
  have hsum : △ A E K + △ L G C = △ A H K + △ L F C :=
    CommonNotion2 (Prop34.halves_eq hEH) (Prop34.halves_eq hFG)
  refine CommonNotion3 (c := △ A E K + △ L G C) (d := △ A H K + △ L F C) ?_ hsum
  calc
    quadArea E B G L + △ E L K + (△ A E K + △ L G C) = △ A B C := by
      rw [hABCD.triangle.area_cut_complement hALC hE hG, area_bac A E L, ← area_cut (A := E) hK,
        area_bac E A K, area_acb E K L]; ac_rfl
    _ = △ A D C := Prop34.halves_eq hABCD
    _ = quadArea H K L F + △ H F D + (△ A H K + △ L F C) := by
      rw [hABCD.reverse.triangle.area_cut_complement hALC (between_symm hH) (between_symm hF),
        area_bac A H L, ← area_cut (A := H) hK, area_bac H A K]
      unfold quadArea
      rw [area_acb H D F, area_acb H F L]; ac_rfl

/-- **I.43, the parallelograms overlapping** (companion of I.43). The parallelograms about the
diameter AC overlap, as in the second of Heath's two figures for Proclus's cases (vol. 1,
p. 341), whose letters these are: AENF is the parallelogram about A and MHCG the one about C,
their corners M and N lie on AC in the order A, M, N, C, EN meets MH at K, and FN meets MG
at L. Proclus, Heath reports, takes the complements to be "the small parallelograms FG, EH",
that is FDGL and EBHK. But "if complements are strictly the areas required to fill up the
original parallelogram", Heath says, they are "(1) the parallelogram FG *minus* the triangle
LMN, and (2) the parallelogram EH *minus* the triangle KMN", and "the respective differences
may be negative". Our magnitudes are added and compared, never taken one from another, so the
equality of Heath's two complements is stated with each triangle added to the other side: the
parallelogram FG and the triangle KMN together are equal to the parallelogram EH and the
triangle LMN together. So stated, it holds also where, as Heath allows, a parallelogram is
less than its triangle. -/
theorem Prop43.overlap {A B C D E F G H K L M N : Point} (hABCD : Parallelogram A B C D)
    (hM : Between A M N) (hN : Between M N C)
    (hE : Between A E B) (hH : Between B H C) (hG : Between C G D) (hF : Between D F A)
    (hEF : Parallelogram A E N F) (hHG : Parallelogram M H C G)
    (hEKN : Between E K N) (hMKH : Between M K H) (hMLG : Between M L G)
    (hFLN : Between F L N) :
    quadArea F D G L + △ K M N = quadArea E B H K + △ L M N := by
  have hANC : Between A N C :=
    between_symm (between_of_between_right (between_symm hN) (between_symm hM))
  /- On each side of AC, the half of ABCD with the overlap triangle decomposes into the two
     corner halves and the small parallelogram (Proclus's complement). -/
  have side_eq : ∀ {P Q R S : Point}, Triangle A P C → Between A Q P → Between P R C →
      Between Q S N → Between M S R →
      △ A P C + △ S M N = △ A Q N + △ M R C + quadArea Q P R S := by
    intro P Q R S hT hQ hR hQS hMS
    rw [hT.area_cut_complement hANC hQ hR, area_bac M R C, ← area_cut (A := R) hN,
      area_cba R M N, ← area_cut (A := N) hMS, ← quadArea_reverse Q P R N,
      quadArea_eq_add_of_between hQS, quadArea_reverse Q P R S,
      area_bac S N R, area_bac N R C, area_cba S M N]
    ac_rfl
  have hB := side_eq hABCD.triangle hE hH hEKN hMKH
  have hD := side_eq hABCD.reverse.triangle (between_symm hF) (between_symm hG) hFLN hMLG
  have hsum : △ A F N + △ M G C = △ A E N + △ M H C :=
    CommonNotion2 (Prop34.halves_eq hEF).symm (Prop34.halves_eq hHG).symm
  refine CommonNotion3 (c := △ A F N + △ M G C) (d := △ A E N + △ M H C) ?_ hsum
  calc
    quadArea F D G L + △ K M N + (△ A F N + △ M G C) = △ A D C + △ L M N + △ K M N := by
      rw [hD]; ac_rfl
    _ = △ A B C + △ K M N + △ L M N := by rw [Prop34.halves_eq hABCD]; ac_rfl
    _ = quadArea E B H K + △ L M N + (△ A E N + △ M H C) := by rw [hB]; ac_rfl

end Elements.BookI
