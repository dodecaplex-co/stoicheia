import Elements.Figure.Basics
import Elements.BookIII.Squares
import Elements.BookI.Helpers
import Elements.BookI.Prop05
import Elements.BookI.Prop32
import Elements.BookIII.Prop02

/-!
# Book III, Proposition 20

Euclid's text, in Heath's translation: [`heath/III/20.md`](../../heath/III/20.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Euclid's angle at the centre is an angle as he defines angles, less than two right angles.
Such an angle BEC has the circumference BC, on which the angle BAC stands, as its base
only when the centre E lies on A's side of BC. With E on BC, B, E and C are in a straight
line, and to Euclid that is no angle; with E beyond BC the angle BEC stands on the other
circumference, the one through A. So the statement asks that E and A lie on the same side
of BC (`SameSideOf E A B C`): Euclid's setting-out, said of the figure he draws. There B,
E and C make a triangle, and our `∠ B E C` is an angle of it, less than two right angles
(`BookI.Prop13.angle_lt_two_right`). Heath: Euclid "had no idea of III. 20 applying *in
terms* … to the case where the angle at the circumference, or the angle in the segment, is
*obtuse*" (vol. 2, p. 48).

The proof is Euclid's, by his two figures: the centre within the angle BAC, where the
doubles BEF and FEC are added, and the centre outside the angle BDC, where one double is
taken from the other. It also writes out the case he leaves out, the centre on AB or on AC,
which Heath calls "properly left out" (vol. 2, p. 49).

The proof cites III.2, which Heath's brackets for III.20 do not give: in the first figure
the crossing X of AF with BC is within the circle, and so between A and F. That the centre
is on A's side of BC then puts E between A and X, so that EF falls within the angle BEC
and the angles BEF, FEC make it up. Euclid reads this off his figure. The rule that a
point within a circle, on a straight line through two points of it, is between them
(`Tacit.between_of_inside_chord`, System E's Circle 1) is proved after III.2, from it. The
proof uses it for X; in the second figure, where EC crosses DB between D and B; and where
the centre is on AB or on AC.

The extension to an angle at the centre greater than two right angles, which Heath
reports from the early editors and from Heron (vol. 2, pp. 47–48), is not this
proposition. With the angle of two right angles, it is the companion `Prop20.general`, in
`Elements/BookIII/CentreAngles.lean`, which comes after III.21; III.21 is proved without
it.
-/

namespace Elements.BookIII

open Tacit

/-- In a circle the angle at the centre is double of the angle at the circumference, when the angles
have the same circumference as base. -/
theorem Prop20 {A B C E : Point} {ABC : Circle} (hE : Centre E ABC) (hA : OnCircle A ABC)
    (hB : OnCircle B ABC) (hC : OnCircle C ABC) (hEA : SameSideOf E A B C) :
    ∠ B E C = ∠ B A C + ∠ B A C := by
  -- Let ABC be a circle, let the angle BEC be an angle at its centre, and the angle BAC an
  -- angle at the circumference, and let them have the same circumference BC as base;
  -- I say that the angle BEC is double of the angle BAC.
  have hBCA : Triangle B C A := hEA.symm.triangle
  have hAE : A ≠ E := ne_of_centre_of_on hE hA
  have hAB : A ≠ B := hBCA.ne₁₃.symm
  have hAC : A ≠ C := hBCA.ne₂₃.symm
  -- For let AE be joined and drawn through to F.
  obtain ⟨AE, hA_AE, hE_AE⟩ := Postulate1 A E hAE
  obtain ⟨F, hF, hF_AE, hFEA⟩ := line_circle_beyond (centre_inside hE) hE_AE hA_AE hAE
  have hAEF : Between A E F := between_symm hFEA
  /- We write Euclid's isosceles-triangle argument once, for any letters, and use it again
     at C and at D. -/
  have double : ∀ {A B F : Point}, OnCircle A ABC → OnCircle B ABC → Between A E F →
      Triangle A E B → ∠ B E F = ∠ E A B + ∠ E A B := by
    intro A B F hA hB hAEF hAEB
    -- Then, since EA is equal to EB,
    have hEAEB : ‖E A‖ = ‖E B‖ := Definition15 hE hA hB
    -- the angle EAB is also equal to the angle EBA; [I. 5]
    have h5 : ∠ E A B = ∠ E B A := BookI.Prop5.base hAEB.bac hEAEB
    -- therefore the angles EAB, EBA are double of the angle EAB.
    have hdouble : ∠ E A B + ∠ E B A = ∠ E A B + ∠ E A B := by rw [← h5]
    -- But the angle BEF is equal to the angles EAB, EBA; [I. 32]
    have h32 : ∠ B E F = ∠ E A B + ∠ E B A := by
      rw [(BookI.Prop32 hAEB.cab).1 hAEF, angle_symm hAEB.ne₁₃.symm hAEB.ne₁₂.symm]
      ac_rfl
    -- therefore the angle BEF is also double of the angle EAB.
    exact h32.trans hdouble
  have whole : SameSideOf E C A B → SameSideOf E B A C →
      ∠ B E C = ∠ B A C + ∠ B A C := by
    intro hEC hEB
    have hAEB : Triangle A E B := hEC.triangle.acb
    have hAEC : Triangle A E C := hEB.triangle.acb
    have hFEB : ∠ B E F = ∠ E A B + ∠ E A B := double hA hB hAEF hAEB
    -- For the same reason
    -- the angle FEC is also double of the angle EAC.
    have hFEC : ∠ C E F = ∠ E A C + ∠ E A C := double hA hC hAEF hAEC
    -- Therefore the whole angle BEC is double of the whole angle BAC.
    /- AE meets BC at X. Because E and A are on the same side of BC,
       E is before X along AF. Thus EX divides the ordinary angle BEC. -/
    obtain ⟨X, hBXC, hX⟩ := crossbar hEC hEB
    have hAXF : Between A X F :=
      between_of_inside_chord (hX.onLine hA_AE hE_AE) hA_AE hF_AE (Prop2 hB hC X hBXC)
        hA hF (ne_of_between_ends hAEF)
    obtain ⟨N, hB_N, hC_N⟩ := Postulate1 B C hBCA.ne₁₂
    have hX_N : OnLine X N := on_line_of_between_ends hBXC hB_N hC_N
    have hE_N : ¬ OnLine E N := hEA.triangle.off_line hB_N hC_N
    have hEX : E ≠ X := fun e => hE_N (e ▸ hX_N)
    have hAEX : Between A E X := by
      rcases between_cases hAE hEX (ne_of_between hAXF) hA_AE hE_AE
          (hX.onLine hA_AE hE_AE) with h | h | h
      · exact h
      · exact absurd h (OnRay.not_between (OnRay.of_between hAEF) (OnRay.of_between hAXF))
      · exact absurd (same_side_symm (hEA.sameSide hB_N hC_N)) (pasch3 h hX_N)
    have hXray : OnRay X E F := OnRay.of_between (between_inner hAEX hAXF)
    have hsum : ∠ B E C = ∠ B E F + ∠ F E C := by
      rw [angle_add_of_between hEA.triangle hBXC,
        angle_onRay_right hXray (ne_of_centre_of_on hE hB),
        angle_onRay_left hXray (ne_of_centre_of_on hE hC)]
    rw [hsum, angle_add_of_between hBCA hBXC,
      angle_onRay_right hX hAB.symm, angle_onRay_left hX hAC.symm,
      angle_symm (ne_of_between (between_symm hAEF)) (ne_of_centre_of_on hE hC), hFEB, hFEC,
      angle_symm hAE.symm hAB.symm]
    ac_rfl
  -- Again let another straight line be inflected, and let there be another angle BDC; let DE
  -- be joined and produced to G.
  have across : ∀ {B C D : Point}, OnCircle B ABC → OnCircle C ABC → OnCircle D ABC →
      OppositeSidesOf E C D B → ∠ B E C = ∠ B D C + ∠ B D C := by
    intro B C D hB hC hD hEC
    have hDE : D ≠ E := ne_of_centre_of_on hE hD
    obtain ⟨DE, hD_DE, hE_DE⟩ := Postulate1 D E hDE
    obtain ⟨G, -, -, hGED⟩ := line_circle_beyond (centre_inside hE) hE_DE hD_DE hDE
    have hDEG : Between D E G := between_symm hGED
    have hDB : D ≠ B := hEC.1
    obtain ⟨L, hD_L, hB_L⟩ := Postulate1 D B hDB
    obtain ⟨Y, hY_L, hEYC⟩ := (hEC.2 L hD_L hB_L).exists_between
    have hY_in : InsideCircle Y ABC :=
      InsideCircle.of_between_centre hE hC hEYC
    have hDYB : Between D Y B := between_of_inside_chord hY_L hD_L hB_L hY_in hD hB hDB
    have hDBE : Triangle D B E := hEC.triangle
    have hDBC : Triangle D B C := hEC.symm.triangle
    have hDY : D ≠ Y := ne_of_between hDYB
    have hECD : Triangle E C D := by
      rintro ⟨K, hE_K, hC_K, hD_K⟩
      have hY_K : OnLine Y K := on_line_of_between_ends hEYC hE_K hC_K
      exact hDBC.off_line hD_L hB_L ((line_unique hDY hD_K hY_K hD_L hY_L) ▸ hC_K)
    have hDEC : Triangle D E C := hECD.cab
    have hDEB : Triangle D E B := hDBE.acb
    -- Similarly then we can prove that the angle GEC is double of the angle EDC,
    have hGEC : ∠ C E G = ∠ E D C + ∠ E D C := double hD hC hDEG hDEC
    -- of which the angle GEB is double of the angle EDB;
    have hGEB : ∠ B E G = ∠ E D B + ∠ E D B := double hD hB hDEG hDEB
    -- therefore the angle BEC which remains is double of the angle BDC.
    /- B lies within the angle EDC, and within the angle GEC. -/
    have hsplitD : ∠ E D C = ∠ E D B + ∠ B D C := by
      rw [angle_add_of_between hECD hEYC, angle_onRay_right (OnRay.of_between hDYB) hDEC.ne₁₂.symm,
        angle_onRay_left (OnRay.of_between hDYB) hDBC.ne₁₃.symm]
    obtain ⟨K, hE_K, hG_K⟩ := Postulate1 E G (ne_of_between (between_symm hDEG)).symm
    have hD_K : OnLine D K := on_line_of_between (between_symm hDEG) hG_K hE_K
    have hY_K : ¬ OnLine Y K := fun hY_K =>
      hDBE.off_line hD_L hB_L ((line_unique hDY hD_K hY_K hD_L hY_L) ▸ hE_K)
    have hBC_EG : SameSideOf B C E G :=
      SameSideOf.of_line (ne_of_between (between_symm hDEG)).symm hE_K hG_K
        (same_side_trans (pasch2 hDYB hD_K hY_K) (pasch2 hEYC hE_K hY_K))
    have hBG_EC : SameSideOf B G E C := by
      have hDG : OppositeSidesOf D G E C := (OppositeSidesOf.of_between hECD.bac hDEG).swap
      obtain ⟨P, hE_P, hC_P⟩ := Postulate1 E C hECD.ne₁₂
      have hY_P : OnLine Y P := on_line_of_between_ends hEYC hE_P hC_P
      have hD_P : ¬ OnLine D P := hECD.off_line hE_P hC_P
      have hB_P : ¬ OnLine B P := fun hB_P =>
        hD_P (on_line_of_between (between_symm hDYB) hB_P hY_P)
      have hDB : OppositeSidesOf D B E C :=
        OppositeSidesOf.of_line hECD.ne₁₂ hE_P hC_P ⟨hD_P, hB_P, pasch3 hDYB hY_P⟩
      exact OppositeSidesOf.sameSideOf hDB hDG
    have hsplitE : ∠ G E C = ∠ G E B + ∠ B E C := angle_add_of_within hBC_EG hBG_EC
    have h := hsplitE
    rw [angle_symm (ne_of_between (between_symm hDEG)) hDEC.ne₂₃.symm, hGEC,
      angle_symm (ne_of_between (between_symm hDEG)) hDEB.ne₂₃.symm, hGEB, hsplitD] at h
    apply CommonNotion3 (c := ∠ E D B + ∠ E D B) (d := ∠ E D B + ∠ E D B) _ rfl
    rw [add_comm, ← h]
    ac_rfl
  -- Therefore etc.
  /- Now we find which of Euclid's figures we are in: E is on AB or on AC, within the
     angle BAC, or outside it. The hypothesis keeps E on A's side of BC. -/
  obtain ⟨L, hA_L, hB_L⟩ := Postulate1 A B hAB
  obtain ⟨M, hA_M, hC_M⟩ := Postulate1 A C hAC
  have hC_L : ¬ OnLine C L := hBCA.cab.off_line hA_L hB_L
  have hB_M : ¬ OnLine B M := hBCA.cab.acb.off_line hA_M hC_M
  by_cases hE_L : OnLine E L
  · /- E is on AB, the case Euclid leaves out. E lies between A and B, on A's side of BC, so
       the angle at the centre is the angle BEC, which is the angle FEC. -/
    have hAEB : Between A E B := between_of_inside_chord hE_L hA_L hB_L (centre_inside hE) hA hB hAB
    have hAEC : Triangle A E C := Triangle.of_line hA_L hE_L hAE hC_L
    rw [angle_onRay_left (OnRay.of_between_between hAEF hAEB) hAEC.ne₂₃.symm,
      angle_symm (ne_of_between (between_symm hAEF)) hAEC.ne₂₃.symm, double hA hC hAEF hAEC,
      angle_onRay_left (OnRay.of_between hAEB) hAC.symm]
  by_cases hE_M : OnLine E M
  · /- E is on AC: the same, with B and C exchanged. -/
    have hAEC : Between A E C := between_of_inside_chord hE_M hA_M hC_M (centre_inside hE) hA hC hAC
    have hAEB : Triangle A E B := Triangle.of_line hA_M hE_M hAE hB_M
    rw [angle_symm (ne_of_centre_of_on hE hB) (ne_of_centre_of_on hE hC),
      angle_onRay_left (OnRay.of_between_between hAEF hAEC) hAEB.ne₂₃.symm,
      angle_symm (ne_of_between (between_symm hAEF)) hAEB.ne₂₃.symm, double hA hB hAEF hAEB,
      angle_onRay_left (OnRay.of_between hAEC) hAB.symm, angle_symm hAC.symm hAB.symm]
  by_cases hs1 : SameSide E C L
  · by_cases hs2 : SameSide E B M
    · exact whole (SameSideOf.of_line hAB hA_L hB_L hs1) (SameSideOf.of_line hAC hA_M hC_M hs2)
    · /- Euclid's second figure, with B and C exchanged: the centre is on A's side of BC. -/
      have hEB : OppositeSidesOf E B A C := OppositeSidesOf.of_line hAC hA_M hC_M ⟨hE_M, hB_M, hs2⟩
      rw [angle_symm (ne_of_centre_of_on hE hB) (ne_of_centre_of_on hE hC), across hC hB hA hEB,
        angle_symm hAC.symm hAB.symm]
  · /- Euclid's second figure: the centre is on A's side of BC. -/
    have hEC : OppositeSidesOf E C A B := OppositeSidesOf.of_line hAB hA_L hB_L ⟨hE_L, hC_L, hs1⟩
    exact across hB hC hA hEC
  -- Q. E. D.

end Elements.BookIII
