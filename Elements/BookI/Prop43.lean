import Elements.Figure.Basics
import Elements.BookI.Prop34
import Elements.BookI.HelpersComplements

/-!
# Book I, Proposition 43

Euclid's text, in Heath's translation: [`heath/I/43.md`](../../heath/I/43.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

`Prop43` states the proposition in three cases: Euclid's figure, where the parallelograms
about the diameter meet at one point K of it; then Proclus's two further cases, as Heath
gives them (vol. 1, p. 341), where they stand apart and where they overlap. Its proof
carries Euclid's argument for his figure, and takes the other two cases from the companions
`Prop43.apart` and `Prop43.overlap`, proved in `HelpersComplements.lean`. The companion
`Prop43.special` keeps Euclid's figure alone.
-/

namespace Elements.BookI

open Tacit

/-- In any parallelogram the complements of the parallelograms about the diameter are equal to one
another. -/
theorem Prop43 :
    (∀ {A B C D E F G H K : Point}, (hABCD : Parallelogram A B C D) → (hK : Between A K C) →
      (hE : Between A E B) → (hG : Between B G C) → (hF : Between C F D) → (hH : Between D H A) →
      (hEH : Parallelogram A E K H) → (hFG : Parallelogram K G C F) →
      quadArea E B G K = quadArea H K F D) ∧
    (∀ {A B C D E F G H K L : Point}, (hABCD : Parallelogram A B C D) →
      (hK : Between A K L) → (hL : Between K L C) →
      (hE : Between A E B) → (hG : Between B G C) → (hF : Between C F D) → (hH : Between D H A) →
      (hEH : Parallelogram A E K H) → (hFG : Parallelogram L G C F) →
      quadArea E B G L + △ E L K = quadArea H K L F + △ H F D) ∧
    (∀ {A B C D E F G H K L M N : Point}, (hABCD : Parallelogram A B C D) →
      (hM : Between A M N) → (hN : Between M N C) →
      (hE : Between A E B) → (hH : Between B H C) → (hG : Between C G D) → (hF : Between D F A) →
      (hEF : Parallelogram A E N F) → (hHG : Parallelogram M H C G) →
      (hEKN : Between E K N) → (hMKH : Between M K H) → (hMLG : Between M L G) →
      (hFLN : Between F L N) →
      quadArea F D G L + △ K M N = quadArea E B H K + △ L M N) := by
  refine ⟨?_, Prop43.apart, Prop43.overlap⟩
  intro A B C D E F G H K hABCD hK hE hG hF hH hEH hFG
  -- Let ABCD be a parallelogram, and AC its diameter; and about AC let EH, FG be
  -- parallelograms, and BK, KD the so-called complements;
  -- I say that the complement BK is equal to the complement KD.
  -- For, since ABCD is a parallelogram, and AC its diameter, the triangle ABC is equal to the
  -- triangle ACD. [I. 34]
  have hABC_ADC : △ A B C = △ A D C := Prop34.halves_eq hABCD
  -- Again, since EH is a parallelogram, and AK is its diameter, the triangle AEK is equal to
  -- the triangle AHK.
  have hAEK_AHK : △ A E K = △ A H K := Prop34.halves_eq hEH
  -- For the same reason the triangle KFC is also equal to KGC.
  have hKFC_KGC : △ K F C = △ K G C := (Prop34.halves_eq hFG).symm
  -- Now, since the triangle AEK is equal to the triangle AHK, and KFC to KGC, the triangle AEK
  -- together with KGC is equal to the triangle AHK together with KFC. [C. N. 2]
  have hsum : △ A E K + △ K G C = △ A H K + △ K F C :=
    CommonNotion2 hAEK_AHK hKFC_KGC.symm
  -- And the whole triangle ABC is also equal to the whole ADC; therefore the complement BK
  -- which remains is equal to the complement KD which remains. [C. N. 3]
  have hABC := hABCD.triangle.area_cut_complement hK hE hG
  have hADC := hABCD.reverse.triangle.area_cut_complement hK (between_symm hH) (between_symm hF)
  rw [quadArea_reverse H K F D] at hADC
  refine CommonNotion3 (c := △ A E K + △ K G C) (d := △ A H K + △ K F C) ?_ hsum
  calc
    quadArea E B G K + (△ A E K + △ K G C) = △ A B C := by rw [hABC]; ac_rfl
    _ = △ A D C := hABC_ADC
    _ = quadArea H K F D + (△ A H K + △ K F C) := by rw [hADC]; ac_rfl
  -- Therefore etc.
  -- Q. E. D.

/-- **I.43, special** (companion of I.43). Euclid's figure: the parallelograms EH and FG
about the diameter AC meet at one point K of it, and the complements BK and KD, the
four-sided figures EBGK and HKFD, are equal. This is the first of the three cases `Prop43`
states, and was `Prop43`'s former statement; it is derived from `Prop43`, which also
states Proclus's cases, the parallelograms apart and overlapping. -/
theorem Prop43.special {A B C D E F G H K : Point} (hABCD : Parallelogram A B C D)
    (hK : Between A K C) (hE : Between A E B) (hG : Between B G C) (hF : Between C F D)
    (hH : Between D H A) (hEH : Parallelogram A E K H) (hFG : Parallelogram K G C F) :
    quadArea E B G K = quadArea H K F D :=
  Prop43.1 hABCD hK hE hG hF hH hEH hFG

end Elements.BookI
