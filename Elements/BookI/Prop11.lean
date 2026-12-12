import Elements.Figure.Basics
import Elements.BookI.Prop01
import Elements.BookI.Prop03
import Elements.BookI.Prop08

/-!
# Book I, Proposition 11

Euclid's text, in Heath's translation: [`heath/I/11.md`](../../heath/I/11.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

"At right angles to the given straight line AB" is said here of every point P of
the straight line AB other than C: the angle PCF is right, whichever way along
AB from C the point P lies. `Prop11` states Euclid's problem with only AB and C
given (Heath, vol. 1, p. 269), and gives F off AB, so that CF is set up on AB
as Definition I.10 asks (Heath, vol. 1, p. 153).

The helper `Prop11.construction` keeps the sided construction: given Q off AB,
it puts F on Q's side. I.13, I.46 and I.48 need that choice, and I.1's helper
`Prop1.construction` builds the equilateral triangle there. Euclid's sentences
below remain in this helper. `Prop11` takes any Q by Book Zero's
`exists_off_line`, applies the construction, and concludes that F is off AB.
The former companion Prop11.euclid is a deprecated alias in `Elements/Deprecated.lean`.
-/

namespace Elements.BookI

open Tacit

/-- To draw a straight line at right angles to a given straight line from a given point on it. -/
theorem Prop11 {A B C : Point} (hAB : A ≠ B) (hC : Collinear A B C) :
    ∃ F : Point, ¬ Collinear A B F ∧ ∀ P : Point, Collinear A B P → P ≠ C → ∠ P C F = ∟ := by
  obtain ⟨Q, hQ, -⟩ := exists_off_line hAB []
  obtain ⟨F, hFQ, hF⟩ := construction hAB hC hQ
  exact ⟨F, hFQ.triangle, hF⟩
where
  /-- I.11's construction, putting F on the side of AB where a given point Q is. -/
  construction {A B C Q : Point} (hAB : A ≠ B) (hC : Collinear A B C) (hQ : ¬ Collinear A B Q) :
      ∃ F : Point, SameSideOf F Q A B ∧ ∀ P : Point, Collinear A B P → P ≠ C → ∠ P C F = ∟ := by
    -- Let AB be the given straight line, and C the given point on it.
    /- Our proof names the straight line AB (Post. 1), with C on it and Q off it. -/
    obtain ⟨AB, hA_AB, hB_AB⟩ := Postulate1 A B hAB
    have hC_AB : OnLine C AB := onLine_of_collinear hAB hC hA_AB hB_AB
    have hQ_AB : ¬ OnLine Q AB := fun h => hQ ⟨AB, hA_AB, hB_AB, h⟩
    -- Thus it is required to draw from the point C a straight line at right angles to the
    -- straight line AB.
    -- Let a point D be taken at random on AC;
    /- Euclid's figure has C between A and B. In Lean C may be any point of the
       straight line AB, even A itself, and then there is no AC to take D on: B
       will do. All the proof needs is a point D of AB other than C (System E,
       Points 3). -/
    obtain ⟨D, hD_AB, hDC⟩ : ∃ D : Point, OnLine D AB ∧ D ≠ C := by
      by_cases hCA : C = A
      · exact ⟨B, hB_AB, by rw [hCA]; exact hAB.symm⟩
      · obtain ⟨D, hD_AB, hADC, -⟩ := exists_point_between hA_AB hC_AB (Ne.symm hCA) []
        exact ⟨D, hD_AB, (ne_of_between (between_symm hADC)).symm⟩
    -- let CE be made equal to CD; [I. 3]
    /- CE is cut off from DC produced beyond C, far enough for I.3 to have a
       greater straight line to cut it from (`Prop3.produced`, with `produce_longer`
       in Book Zero): the figure's D, C, E in a row. -/
    obtain ⟨E, hDCE, hCE_CD⟩ := Prop3.produced hDC hDC.symm
    have hE_AB : OnLine E AB := on_line_of_between hDCE hD_AB hC_AB
    have hDE : D ≠ E := ne_of_between_ends hDCE
    have hEC : E ≠ C := ne_of_between (between_symm hDCE)
    -- on DE let the equilateral triangle FDE be constructed, [I. 1]
    /- On Q's side of DE, which is Q's side of AB: one straight line passes
       through D and E. -/
    obtain ⟨F, ⟨-, -, hEF_FD⟩, hFQ⟩ := Prop1.construction D E hDE Q
    have hF_Q : SameSide F Q AB :=
      (hFQ (Triangle.of_line hD_AB hE_AB hDE hQ_AB)).sameSide hD_AB hE_AB
    have hF_AB : ¬ OnLine F AB := not_on_line_of_same_side hF_Q
    -- and let FC be joined;
    /- FC is joined by Postulate 1, as Euclid joins it: F is off AB and C on it. Its incidences put D and E
       off FC, giving the triangles CDF and CEF. -/
    have hFC : F ≠ C := fun h => hF_AB (h ▸ hC_AB)
    obtain ⟨FC, hF_FC, hC_FC⟩ := Postulate1 F C hFC
    -- I say that the straight line FC has been drawn at right angles to the given straight line
    -- AB from C the given point on it.
    -- For, since DC is equal to CE,
    have hDC_CE : ‖D C‖ = ‖C E‖ := (len_symm D C).trans hCE_CD.symm
    -- and CF is common,
    have hCF : ‖C F‖ = ‖C F‖ := rfl
    -- the two sides DC, CF are equal to the two sides EC, CF respectively;
    have hCD_CE : ‖C D‖ = ‖C E‖ := (len_symm C D).trans hDC_CE
    -- and the base DF is equal to the base FE;
    have hDF_EF : ‖D F‖ = ‖E F‖ := (len_symm D F).trans (hEF_FD.symm)
    -- therefore the angle DCF is equal to the angle ECF; [I. 8]
    have hCDF : Triangle C D F := (Triangle.of_line hC_FC hF_FC hFC.symm fun hD =>
      hF_AB (line_unique hDC hD hC_FC hD_AB hC_AB ▸ hF_FC)).acb
    have hCEF : Triangle C E F := (Triangle.of_line hC_FC hF_FC hFC.symm fun hE =>
      hF_AB (line_unique hEC hE hC_FC hE_AB hC_AB ▸ hF_FC)).acb
    have hDCF_ECF : ∠ D C F = ∠ E C F := Prop8 hCDF hCEF hCD_CE hCF hDF_EF
    -- and they are adjacent angles.
    /- Adjacent: C lies between D and E, and F is off the straight line DE. -/
    have hDCF_FCE : ∠ D C F = ∠ F C E := hDCF_ECF.trans (angle_symm hEC hFC)
    -- But, when a straight line set up on a straight line makes the adjacent angles equal to one
    -- another, each of the equal angles is right; [Def. 10]
    /- Definition I.10 says what a right angle is, and Postulate 4 that every right
       angle is the right angle `∟`. -/
    have hDCF_right : IsRightAngle D C F := ⟨E, hDCE, hCDF.bac, hDCF_FCE⟩
    have hECF_right : IsRightAngle E C F :=
      ⟨D, between_symm hDCE, hCEF.bac, hDCF_ECF.symm.trans (angle_symm hDC hFC)⟩
    -- therefore each of the angles DCF, FCE is right.
    have hDCF : ∠ D C F = ∟ := Postulate4 hDCF_right
    have hFCE : ∠ F C E = ∟ := (angle_symm hFC hEC).trans (Postulate4 hECF_right)
    -- Therefore the straight line CF has been drawn at right angles to the given straight line
    -- AB from the given point C on it.
    /- Every other point P of AB lies on the ray from C through D, or on the ray
       from C through E (`angle_eq_of_collinear_between` in Book Zero). -/
    exact ⟨F, SameSideOf.of_line hAB hA_AB hB_AB hF_Q, fun P hP hPC =>
      angle_eq_of_collinear_between hDCE
        ⟨AB, hD_AB, hE_AB, onLine_of_collinear hAB hP hA_AB hB_AB⟩
        hPC hFC hDCF ((angle_symm hEC hFC).trans hFCE)⟩
    -- Q. E. F.

end Elements.BookI
