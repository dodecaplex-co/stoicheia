import Elements.Figure.Basics
import Elements.BookIII.Squares
import Elements.BookI.Prop20
import Elements.BookIII.Prop06
import Elements.BookIII.Touching

/-!
# Book III, Proposition 12

Euclid's text, in Heath's translation: [`heath/III/12.md`](../../heath/III/12.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

Contact without is said at the point A (`TouchesExternallyAt`): near A no point is within
both circles. The proof reads from its figure that C, where FG meets ABC, comes before D,
where it meets ADE. Heath: it "is valid provided only that ... C is not within the circle
ADE and D is not within the circle ABC", and "equally valid whether C, D coincide or the
successive points are, as drawn in the figure, in the order F, C, D, G" (vol. 2, p. 28).
That C is not within ADE is proved before the proposition, by Heath's three common points
(pp. 28 to 29): `Touching.external_apart`, in `Elements/BookIII/Touching.lean`, whose head
says what does the work there. As Heath allows, C and D may be one point, so "the whole FG
is greater than FA, AG" is proved as "not less", which is all the contradiction with I.20
needs.
-/

namespace Elements.BookIII

open Tacit

/-- Each centre is outside the other circle when no point is within both.
If the centre lay on the other circle, a point sufficiently near it towards
the other centre would be within both. III.12 does not use this lemma: it asks that no
point anywhere be within both circles, which contact at a point gives only once III.12 is
proved (`TouchesExternallyAt.whole`). III.12 uses `Touching.external_centre_outside`. -/
theorem Prop12.centre_outside {A F G : Point} {α β : Circle}
    (hF : Centre F α) (hG : Centre G β) (hA : OnCircle A α) (hFG : F ≠ G)
    (hout : ∀ P, InsideCircle P α → ¬ InsideCircle P β) : OutsideCircle F β := by
  refine ⟨hout F (centre_inside hF), ?_⟩
  intro hF_on
  obtain ⟨P, hFPG, hP⟩ := exists_between_nearer (O := F) (C := A) hFG (Or.inl rfl)
    (by rw [len_self]; exact len_pos (ne_of_centre_of_on hF hA).symm)
  exact hout P (inside_of_len_lt hF hA hP)
    (InsideCircle.of_between_centre hG hF_on (between_symm hFPG))

/-- If two circles touch one another externally, the straight line joining their centres will pass
through the point of contact. -/
theorem Prop12 {A F G : Point} {ABC ADE : Circle} (hF : Centre F ABC) (hG : Centre G ADE)
    (htouch : TouchesExternallyAt ABC ADE A) :
    Between F A G := by
  -- For let the two circles ABC, ADE touch one another externally at the point A, and let the
  -- centre F of ABC, and the centre G of ADE, be taken;
  /- As in III.11, the centres differ by III.6, so FG is a straight line. Each centre is
     outside the other circle, as the figure shows: a point of AF near A would otherwise
     be within both circles [III. 2] (`Touching.external_centre_outside`). And no point of
     ABC is within ADE: Heath's proviso, proved from the contact at A
     (`Touching.external_apart`; vol. 2, pp. 28 to 29). -/
  have hFG : F ≠ G := fun e => Prop6 htouch.touch ⟨hF, e ▸ hG⟩
  have hFout : OutsideCircle F ADE :=
    Touching.external_centre_outside hF htouch.1 htouch.2.1 htouch.2.2.2
  have hGout : OutsideCircle G ABC :=
    Touching.external_centre_outside hG htouch.2.1 htouch.1 htouch.symm.2.2.2
  have hapart := Touching.external_apart hG hF htouch.symm
  obtain ⟨hA₁, hA₂, -, γ, hγ, hnear⟩ := htouch
  have hFA : F ≠ A := (ne_of_centre_of_on hF hA₁).symm
  have hGA : G ≠ A := (ne_of_centre_of_on hG hA₂).symm
  obtain ⟨L, hF_L, hG_L⟩ := Postulate1 F G hFG
  -- I say that the straight line joined from F to G will pass through the point of contact at
  -- A.
  -- For suppose it does not, but, if possible, let it pass as FCDG, and let AF, AG be joined.
  have hnot : ¬ ¬ Between F A G := by
    intro hFAG
    /- If A lay on FG produced, either way, the nearer centre M would lie between A and
       the farther, and a point of AM near A would be within both circles: the case Heath
       says Euclid "would in any case have left to the reader" (vol. 2, p. 29). -/
    have hA_L : ¬ OnLine A L := by
      intro hA_L
      obtain ⟨K, hK, -⟩ := exists_point_on_circle γ []
      have hAK : A ≠ K := (ne_of_centre_of_on hγ hK).symm
      have near : ∀ M : Point, A ≠ M → ∃ P : Point, Between A P M ∧ InsideCircle P γ := by
        intro M hAM
        obtain ⟨P, hAPM, hP⟩ := exists_between_nearer (O := A) (P := A) (Q := M) (C := K)
          hAM (Or.inl rfl) (by rw [len_self]; exact len_pos hAK)
        exact ⟨P, hAPM, inside_of_len_lt hγ hK hP⟩
      rcases between_cases hFA hGA.symm hFG hF_L hA_L hG_L with h | h | h
      · exact hFAG h
      · obtain ⟨P, hAPF, hPγ⟩ := near F hFA.symm
        exact hnear P hPγ (InsideCircle.of_between_centre hF hA₁ (between_symm hAPF))
          (InsideCircle.of_between_centre hG hA₂
            (between_symm (between_of_between_left h hAPF)))
      · obtain ⟨P, hAPG, hPγ⟩ := near G hGA.symm
        exact hnear P hPγ
          (InsideCircle.of_between_centre hF hA₁
            (between_symm (between_of_between_left (between_symm h) hAPG)))
          (InsideCircle.of_between_centre hG hA₂ (between_symm hAPG))
    obtain ⟨C, hC, -, hFCG⟩ := line_circle_between (centre_inside hF) hF_L hGout hG_L
    obtain ⟨D, hD, -, -⟩ := line_circle_between (centre_inside hG) hG_L hFout hF_L
    -- Then, since the point F is the centre of the circle ABC,
    -- FA is equal to FC.
    have h1 : ‖F A‖ = ‖F C‖ := Definition15 hF hA₁ hC
    -- Again, since the point G is the centre of the circle ADE,
    -- GA is equal to GD.
    have h2 : ‖G A‖ = ‖G D‖ := Definition15 hG hA₂ hD
    -- But FA was also proved equal to FC;
    -- therefore FA, AG are equal to FC, GD,
    have h3 : ‖F A‖ + ‖A G‖ = ‖F C‖ + ‖G D‖ := by
      rw [h1, len_symm A G, h2]
    -- so that the whole FG is greater than FA, AG;
    /- C is not within ADE (`hapart`), so GC is not less than GD. C and D may be one
       point, as Heath allows, so "not less" is what is proved. -/
    have hC_out : ¬ ‖G C‖ < ‖G A‖ := fun h => hapart C hC (inside_of_len_lt hG hA₂ h)
    have h4 : ‖F A‖ + ‖A G‖ ≤ ‖F G‖ := by
      intro h
      rw [h3, ← len_add_of_between hFCG] at h
      have hlt := Magnitude.lt_of_add_lt_add_left h
      rw [len_symm C G, ← h2] at hlt
      exact hC_out hlt
    -- but it is also less [I. 20]: which is impossible.
    exact h4 (BookI.Prop20 (Triangle.of_line hF_L hG_L hFG hA_L).cab).1
  -- Therefore the straight line joined from F to G will not fail to pass through the point of
  -- contact at A;
  -- therefore it will pass through it.
  exact Classical.byContradiction hnot
  -- Therefore etc.
  -- Q. E. D.]

end Elements.BookIII
