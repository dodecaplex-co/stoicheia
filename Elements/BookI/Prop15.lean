import Elements.Figure.Basics
import Elements.BookI.Prop13

/-!
# Book I, Proposition 15

Euclid's text, in Heath's translation: [`heath/I/15.md`](../../heath/I/15.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.
-/

namespace Elements.BookI

open Tacit

/-- If two straight lines cut one another, they make the vertical angles equal to one another. -/
theorem Prop15 {A B C D E : Point} (hAEB : Between A E B) (hCED : Between C E D)
    (hC : ¬ Collinear A B C) :
    ∠ A E C = ∠ D E B ∧ ∠ C E B = ∠ A E D := by
  -- For let the straight lines AB, CD cut one another at the point E;
  have hA_E : A ≠ E := ne_of_between hAEB
  have hB_E : B ≠ E := ne_of_between (between_symm hAEB)
  have hC_E : C ≠ E := ne_of_between hCED
  have hD_E : D ≠ E := ne_of_between (between_symm hCED)
  -- I say that the angle AEC is equal to the angle DEB,
  -- and the angle CEB to the angle AED.
  /- Euclid proves CEA equal to BED and then says "similarly" for CEB and DEA.
     We give his argument once over any two crossing straight lines at E and apply
     it to both pairs. That the two straight lines really cross, so that A is off
     CD and D is off AB, is what Euclid sees in his figure (`Triangle.of_between_*`). -/
  have vert : ∀ {A B C D : Point}, Between A E B → Between C E D → ¬ Collinear A B C →
      ∠ C E A = ∠ B E D := by
    intro A B C D hAEB hCED hC
    have hAEC : Triangle A E C := Triangle.of_between_left hC hAEB
    have hCDA : Triangle C D A := hAEC.cba.of_between_extend hCED
    have hABD : Triangle A B D := (hAEC.cba.of_between_beyond hCED).cab.of_between_extend hAEB
    have hB_E : B ≠ E := ne_of_between (between_symm hAEB)
    have hD_E : D ≠ E := ne_of_between (between_symm hCED)
  -- For, since the straight line AE stands on the straight line CD, making the angles CEA,
  -- AED,
  -- the angles CEA, AED are equal to two right angles. [I. 13]
    have hCEA_AED : ∠ C E A + ∠ A E D = ∟ + ∟ := Prop13 hCED hCDA
  -- Again, since the straight line DE stands on the straight line AB, making the angles AED,
  -- DEB,
  -- the angles AED, DEB are equal to two right angles. [I. 13]
    have hAED_DEB : ∠ A E D + ∠ D E B = ∟ + ∟ := Prop13 hAEB hABD
  -- But the angles CEA, AED were also proved equal to two right angles;
  -- therefore the angles CEA, AED are equal to the angles AED, DEB. [Post. 4 and C. N. 1]
    /- Post. 4 has done its work already, as in I.11, so only C.N. 1 is left to
       cite. -/
    have hsums : ∠ C E A + ∠ A E D = ∠ A E D + ∠ D E B := CommonNotion1 hCEA_AED hAED_DEB
  -- Let the angle AED be subtracted from each;
  -- therefore the remaining angle CEA is equal to the remaining angle BED. [C. N. 3]
    /- The angle DEB is the angle BED, read the other way round (`angle_symm`). -/
    apply CommonNotion3 (c := ∠ A E D) (d := ∠ A E D) _ rfl
    rw [hsums, add_comm (∠ A E D), angle_symm hD_E hB_E]
  have hCEA_BED : ∠ C E A = ∠ B E D := vert hAEB hCED hC
  -- Similarly it can be proved that the angles CEB, DEA are also equal.
  /- The same argument with A and B exchanged. -/
  have hCEB_DEA : ∠ C E B = ∠ D E A :=
    (vert (between_symm hAEB) hCED (Triangle.bac hC)).trans (angle_symm hA_E hD_E)
  -- Therefore etc.
  /- Euclid's angles CEA and BED are the angles AEC and DEB of the enunciation,
     and DEA is AED, each read the other way round. -/
  exact ⟨by rw [angle_symm hA_E hC_E, hCEA_BED, angle_symm hB_E hD_E],
    by rw [hCEB_DEA, angle_symm hD_E hA_E]⟩
  -- Q. E. D.
  -- [PORISM. From this it is manifest that, if two straight lines cut one another, they will
  -- make the angles at the point of section equal to four right angles.]
  /- Heath, after Heiberg, brackets the Porism as probably not Euclid's, and the
     enunciation does not ask for it, so it is not part of `Prop15`. It is proved just
     below all the same, as `Prop15.porism`: the four angles at E are the two pairs
     that I.13 has just shown to be equal to two right angles each. -/

/-- The Porism to I.15: if two straight lines cut one another, the four angles at the point
of section, AEC, CEB, BED and DEA, are together equal to four right angles. It falls
out of I.13, used twice as in I.15 itself, with C.N. 2 to add the two pairs. -/
theorem Prop15.porism {A B C D E : Point} (hAEB : Between A E B) (hCED : Between C E D)
    (hC : ¬ Collinear A B C) :
    ∠ A E C + ∠ C E B + (∠ B E D + ∠ D E A) = ∟ + ∟ + (∟ + ∟) := by
  have hABD : Triangle A B D :=
    (((Triangle.of_between_left hC hAEB).cba.of_between_beyond hCED).cab.of_between_extend hAEB)
  have hA_E : A ≠ E := ne_of_between hAEB
  have hB_E : B ≠ E := ne_of_between (between_symm hAEB)
  have hD_E : D ≠ E := ne_of_between (between_symm hCED)
  /- CE stands on AB, and so does DE [I. 13]. -/
  have hAEC_CEB : ∠ A E C + ∠ C E B = ∟ + ∟ := Prop13 hAEB hC
  have hBED_DEA : ∠ B E D + ∠ D E A = ∟ + ∟ := by
    rw [add_comm (∠ B E D), angle_symm hD_E hA_E, angle_symm hB_E hD_E]
    exact Prop13 hAEB hABD
  exact CommonNotion2 hAEC_CEB hBED_DEA

end Elements.BookI
