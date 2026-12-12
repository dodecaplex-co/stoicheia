import Elements.Figure.Outlines.LoopFacts
import Elements.Figure.Lists

/-!
# Book Zero: two good rays give one parity

These lemmas compare two good rays (`parity_independent`, brief 0013, section 8, D3).
Nothing in Book Zero cites a proposition of the *Elements*.

The route compares the two rays through the angle between them, rather than through a fan.
Let the rays from X run through Q and through R, not on one straight line, and call a point
*within the angle* when it is on R's side of the straight line XQ and on Q's side of the
straight line XR.

* **One side against the angle** (`side_parity`). A finite straight line whose ends are off
  both straight lines, and which does not pass through X, crosses the two rays together an
  odd number of times exactly when one of its ends is within the angle and the other is not.
  A point of the straight line XQ other than X is on the ray through Q exactly when it is on
  Q's side of XR (`onRay_iff_sameSide`); so it is a matter of where the finite straight line
  crosses the two straight lines, and in what order.
* **Round a closed outline** (`parity_of_angle`). Each corner is the first end of one side
  and the second end of one other, so the ends within the angle, counted over all the sides,
  come in pairs. Hence the crossings of the two rays together are even.
* **Rays on one straight line** (`parity_independent`). A third good ray off that straight line,
  through a point found inside a frame of three corners (`third_ray`), compares with each. It is
  found by the avoidance construction that `good_ray_exists` uses too (`good_ray_avoiding`). The
  parity comparison is proved here so that the intermediate outline lemmas can use it.

Natural numbers count sides and corners only; they measure nothing.
-/

namespace Elements.Figures

open Tacit

namespace Parity

/-! ## Sides of a straight line -/

/-- Two points off a straight line are on one side of it exactly when they agree about a
third point off it. -/
theorem sameSide_iff_iff {A B R : Point} {L : Line} (hA : ¬ OnLine A L)
    (hB : ¬ OnLine B L) (hR : ¬ OnLine R L) :
    SameSide A B L ↔ (SameSide A R L ↔ SameSide B R L) := by
  constructor
  · intro hAB
    exact ⟨fun hAR => same_side_trans hAB hAR,
      fun hBR => same_side_trans (same_side_symm hAB) hBR⟩
  · intro he
    by_cases hAR : SameSide A R L
    · exact same_side_trans (same_side_symm hAR) (same_side_symm (he.mp hAR))
    · rcases same_side_or hA hR hB hAR with h | h
      · exact h
      · exact absurd (he.mpr (same_side_symm h)) hAR

/-- A point on one side with another is on one side with whatever the other is. -/
theorem sameSide_congr {Y A P : Point} {L : Line} (h : SameSide Y A L) :
    SameSide Y P L ↔ SameSide A P L :=
  ⟨fun hY => same_side_trans h hY, fun hA => same_side_trans (same_side_symm h) hA⟩

/-! ## Where a finite straight line meets a ray -/

/-- **A point of a ray's straight line.** Another straight line through X, with Q off it,
cuts the straight line XQ at X; a point of XQ other than X is on the ray through Q exactly
when it is on Q's side of that other straight line. -/
theorem onRay_iff_sameSide {X Q Y : Point} {L' M' : Line} (hXQ : X ≠ Q) (hXℓ : OnLine X L')
    (hQℓ : OnLine Q L') (hXm : OnLine X M') (hQm : ¬ OnLine Q M') (hYℓ : OnLine Y L')
    (hYX : Y ≠ X) : OnRay Y X Q ↔ SameSide Y Q M' := by
  have hℓm : M' ≠ L' := fun e => hQm (e ▸ hQℓ)
  constructor
  · rintro ⟨-, -, -, hn⟩
    refine Classical.byContradiction fun hs => hn ?_
    by_cases hYQ : Y = Q
    · subst hYQ
      exact absurd (same_side_refl hQm) hs
    · exact pasch4 hℓm hXm hXℓ hYℓ hQℓ hYQ hYX (Ne.symm hXQ) hs
  · intro hs
    exact ⟨hXQ, hYX, ⟨L', hXℓ, hQℓ, hYℓ⟩, fun hb => pasch3 hb hXm hs⟩

/-- A finite straight line with one end off the ray's straight line, crossing it at Y,
crosses the ray exactly when Y is on the ray: it meets that straight line only there. -/
theorem crosses_at {X Q A B Y : Point} {L' : Line} (hXℓ : OnLine X L') (hQℓ : OnLine Q L')
    (hAℓ : ¬ OnLine A L') (hY : Between A Y B) (hYℓ : OnLine Y L') :
    RayCrosses X Q (A, B) ↔ OnRay Y X Q := by
  constructor
  · rintro ⟨Z, hZ, hAZB⟩
    have hAZB' : Between A Z B := hAZB
    have hZℓ : OnLine Z L' := hZ.onLine hXℓ hQℓ
    obtain ⟨N, hAN, hBN⟩ := Postulate1 A B (ne_of_between_ends hY)
    have hYN : OnLine Y N := on_line_of_between_ends hY hAN hBN
    have hZN : OnLine Z N := on_line_of_between_ends hAZB' hAN hBN
    by_cases hZY : Z = Y
    · exact hZY ▸ hZ
    · exact absurd (line_unique hZY hZN hYN hZℓ hYℓ ▸ hAN) hAℓ
  · intro h
    exact ⟨Y, h, hY⟩

/-- A ray does not cross a finite straight line whose ends are on one side of the ray's
straight line. -/
theorem not_crosses_of_sameSide {X Q A B : Point} {L' : Line} (hXℓ : OnLine X L')
    (hQℓ : OnLine Q L') (h : SameSide A B L') : ¬ RayCrosses X Q (A, B) := by
  rintro ⟨Z, hZ, hAZB⟩
  exact pasch3 hAZB (hZ.onLine hXℓ hQℓ) h

/-- Two points strictly within a finite straight line, read from one end, come in some
order. -/
theorem between_order {A B Y Z : Point} (hY : Between A Y B) (hZ : Between A Z B)
    (hYZ : Y ≠ Z) : Between A Y Z ∨ Between A Z Y := by
  obtain ⟨N, hAN, hBN⟩ := Postulate1 A B (ne_of_between_ends hY)
  rcases between_cases (ne_of_between hY) hYZ (ne_of_between hZ) hAN
      (on_line_of_between_ends hY hAN hBN) (on_line_of_between_ends hZ hAN hBN) with
    h | h | h
  · exact Or.inl h
  · exact absurd h ((OnRay.of_between hY).not_between (OnRay.of_between hZ))
  · exact Or.inr h

/-! ## One finite straight line against an angle

Throughout, the straight line L' joins X to Q and M' joins X to R, with R off L' and Q off M';
the finite straight line AB has its ends off both and does not pass through X. -/

section Angle

variable {X Q R A B : Point} {ℓ m : Line}

/-- **Across one straight line only.** If AB crosses the straight line XQ but not XR, it
crosses the ray through Q exactly when A is on Q's side of XR, and never the ray through R. -/
theorem one_line_crossed (hXQ : X ≠ Q) (hXℓ : OnLine X L') (hQℓ : OnLine Q L') (hXm : OnLine X M')
    (hRm : OnLine R M') (hQm : ¬ OnLine Q M') (hAℓ : ¬ OnLine A L')
    (hBℓ : ¬ OnLine B L') (hX : ¬ Between A X B) (hℓ : ¬ SameSide A B L')
    (hm : SameSide A B M') :
    (RayCrosses X Q (A, B) ↔ SameSide A Q M') ∧ ¬ RayCrosses X R (A, B) := by
  obtain ⟨Y, hYℓ, hY⟩ := OppositeSides.exists_between ⟨hAℓ, hBℓ, hℓ⟩
  have hYX : Y ≠ X := fun e => hX (e ▸ hY)
  refine ⟨?_, not_crosses_of_sameSide hXm hRm hm⟩
  rw [crosses_at hXℓ hQℓ hAℓ hY hYℓ, onRay_iff_sameSide hXQ hXℓ hQℓ hXm hQm hYℓ hYX]
  exact sameSide_congr (same_side_symm (pasch1 hY hm))

/-- **Across both straight lines, XQ first.** If AB crosses the straight line XQ at Y and
then XR at Z, it crosses the ray through Q exactly when A is on Q's side of XR, and the ray
through R exactly when B is on R's side of XQ. -/
theorem both_lines_crossed (hXQ : X ≠ Q) (hXR : X ≠ R) (hXℓ : OnLine X L')
    (hQℓ : OnLine Q L') (hXm : OnLine X M') (hRm : OnLine R M') (hRℓ : ¬ OnLine R L')
    (hQm : ¬ OnLine Q M') (hAℓ : ¬ OnLine A L') (hAm : ¬ OnLine A M') (hX : ¬ Between A X B)
    {Y Z : Point} (hYℓ : OnLine Y L') (hY : Between A Y B) (hZm : OnLine Z M')
    (hZ : Between A Z B) (hYZ : Between A Y Z) :
    (RayCrosses X Q (A, B) ↔ SameSide A Q M') ∧ (RayCrosses X R (A, B) ↔ SameSide B R L') := by
  have hYX : Y ≠ X := fun e => hX (e ▸ hY)
  have hZX : Z ≠ X := fun e => hX (e ▸ hZ)
  have hYm : ¬ OnLine Y M' := fun h =>
    hRℓ (line_unique hYX h hXm hYℓ hXℓ ▸ hRm)
  have hZℓ : ¬ OnLine Z L' := fun h =>
    hQm (line_unique hZX h hXℓ hZm hXm ▸ hQℓ)
  constructor
  · rw [crosses_at hXℓ hQℓ hAℓ hY hYℓ, onRay_iff_sameSide hXQ hXℓ hQℓ hXm hQm hYℓ hYX]
    exact sameSide_congr (pasch2 (between_symm hYZ) hZm hYm)
  · rw [crosses_at hXm hRm hAm hZ hZm, onRay_iff_sameSide hXR hXm hRm hXℓ hRℓ hZm hZX]
    exact sameSide_congr (pasch2 (between_inner hYZ hZ) hYℓ hZℓ)

/-- **One side against the angle.** The finite straight line AB crosses the rays through Q
and through R together an odd number of times exactly when one of A and B is within the
angle QXR and the other is not. -/
theorem side_parity (hXQ : X ≠ Q) (hXR : X ≠ R) (hXℓ : OnLine X L') (hQℓ : OnLine Q L')
    (hXm : OnLine X M') (hRm : OnLine R M') (hRℓ : ¬ OnLine R L') (hQm : ¬ OnLine Q M')
    (hAℓ : ¬ OnLine A L') (hBℓ : ¬ OnLine B L') (hAm : ¬ OnLine A M') (hBm : ¬ OnLine B M')
    (hX : ¬ Between A X B) :
    (RayCrosses X Q (A, B) ↔ RayCrosses X R (A, B)) ↔
      ((SameSide A R L' ∧ SameSide A Q M') ↔ (SameSide B R L' ∧ SameSide B Q M')) := by
  have eℓ := sameSide_iff_iff hAℓ hBℓ hRℓ (L := L')
  have em := sameSide_iff_iff hAm hBm hQm (L := M')
  by_cases hℓ : SameSide A B L' <;> by_cases hm : SameSide A B M'
  · /- Neither straight line is crossed, and the ends agree about both. -/
    have nQ := not_crosses_of_sameSide hXℓ hQℓ hℓ
    have nR := not_crosses_of_sameSide hXm hRm hm
    grind
  · /- Only XR is crossed. -/
    obtain ⟨hR', nQ⟩ := one_line_crossed hXR hXm hRm hXℓ hQℓ hRℓ hAm hBm hX hm hℓ
    have e₂ : ¬ (SameSide A Q M' ↔ SameSide B Q M') := fun e => hm (em.mpr e)
    grind
  · /- Only XQ is crossed. -/
    obtain ⟨hQ', nR⟩ := one_line_crossed hXQ hXℓ hQℓ hXm hRm hQm hAℓ hBℓ hX hℓ hm
    have e₁ : ¬ (SameSide A R L' ↔ SameSide B R L') := fun e => hℓ (eℓ.mpr e)
    grind
  · /- Both are crossed, at different points, since AB misses X. -/
    have e₁ : ¬ (SameSide A R L' ↔ SameSide B R L') := fun e => hℓ (eℓ.mpr e)
    have e₂ : ¬ (SameSide A Q M' ↔ SameSide B Q M') := fun e => hm (em.mpr e)
    obtain ⟨Y, hYℓ, hY⟩ := OppositeSides.exists_between ⟨hAℓ, hBℓ, hℓ⟩
    obtain ⟨Z, hZm, hZ⟩ := OppositeSides.exists_between ⟨hAm, hBm, hm⟩
    have hYZ : Y ≠ Z := by
      intro e
      subst e
      have hYX : Y ≠ X := fun e => hX (e ▸ hY)
      exact hRℓ (line_unique hYX hZm hXm hYℓ hXℓ ▸ hRm)
    rcases between_order hY hZ hYZ with h | h
    · obtain ⟨hQ', hR'⟩ := both_lines_crossed hXQ hXR hXℓ hQℓ hXm hRm hRℓ hQm hAℓ hAm hX
        hYℓ hY hZm hZ h
      grind
    · obtain ⟨hR', hQ'⟩ := both_lines_crossed hXR hXQ hXm hRm hXℓ hQℓ hQm hRℓ hAm hAℓ hX
        hZm hZ hYℓ hY h
      grind

end Angle

/-! ## Counting round a closed outline -/

/-- The second ends of a chain's segments are its points after the first. -/
theorem segments_map_snd (A' : Point) (l : List Point) :
    (segments (A' :: l)).map Prod.snd = l := by
  induction l generalizing A' with
  | nil => rfl
  | cons b l ih =>
    have he : segments (A' :: b :: l) = (A', b) :: segments (b :: l) := rfl
    rw [he, List.map_cons, ih]

/-- The second ends of the sides are the corners, in another order. -/
theorem sides_map_snd_perm (ps : List Point) : ((sides ps).map Prod.snd).Perm ps := by
  cases ps with
  | nil => exact List.Perm.refl _
  | cons c cs =>
    have he : (sides (c :: cs)).map Prod.snd = cs ++ [c] := segments_map_snd c (cs ++ [c])
    rw [he]
    exact List.perm_append_comm

/-- No two sides of a list of distinct corners end at one corner. -/
theorem sides_pairwise_snd {ps : List Point} (h : ps.Nodup) :
    (sides ps).Pairwise (fun s t => s.2 ≠ t.2) := by
  have hm : ((sides ps).map Prod.snd).Nodup := (sides_map_snd_perm ps).nodup_iff.mpr h
  exact List.pairwise_map.mp hm

/-- Two sides of a list of distinct corners that end at one corner are one side. -/
theorem sides_snd_inj {ps : List Point} (h : ps.Nodup) {s t : Point × Point}
    (hs : s ∈ sides ps) (ht : t ∈ sides ps) (he : s.2 = t.2) : s = t := by
  rcases pairwise_mem (sides_pairwise_snd h) hs ht with e | e | e
  · exact e
  · exact False.elim (e he)
  · exact False.elim (e he.symm)

/-- **Ends counted over the sides come in pairs.** Each corner is the first end of one side
and the second end of one other. -/
theorem ends_count (ps : List Point) (w : Point → Bool) :
    (sides ps).countP (fun s => w s.1) + (sides ps).countP (fun s => w s.2) =
      2 * ps.countP w := by
  have h₁ : (sides ps).countP (fun s => w s.1) = ps.countP w := by
    have hc := List.countP_map (p := w) (f := Prod.fst) (l := sides ps)
    rw [LoopFacts.sides_map_fst] at hc
    exact hc.symm
  have h₂ : (sides ps).countP (fun s => w s.2) = ps.countP w := by
    have hc := List.countP_map (p := w) (f := Prod.snd) (l := sides ps)
    rw [(sides_map_snd_perm ps).countP_eq] at hc
    exact hc.symm
  omega

/-! ## Two good rays -/

/-- **Two good rays not on one straight line**, from a point off the boundary, give the same
parity: each side crosses them together oddly exactly when its ends disagree about the angle
between them, and those ends pair off round the outline. -/
theorem parity_of_angle {ps : List Point} {X Q R : Point} (hX : ¬ LoopBoundary ps X)
    (hQ : GoodRay ps X Q) (hR : GoodRay ps X R) (hXQR : Triangle X Q R) :
    crossingCount ps X Q % 2 = crossingCount ps X R % 2 := by
  classical
  obtain ⟨hXQ, hQV⟩ := hQ
  obtain ⟨hXR, hRV⟩ := hR
  obtain ⟨ℓ, hXℓ, hQℓ⟩ := Postulate1 X Q hXQ
  obtain ⟨m, hXm, hRm⟩ := Postulate1 X R hXR
  have hRℓ : ¬ OnLine R ℓ := fun h => hXQR ⟨ℓ, hXℓ, hQℓ, h⟩
  have hQm : ¬ OnLine Q m := fun h => hXQR ⟨m, hXm, h, hRm⟩
  have offℓ : ∀ V ∈ ps, ¬ OnLine V ℓ := fun V hV h => hQV V hV ⟨ℓ, hXℓ, hQℓ, h⟩
  have offm : ∀ V ∈ ps, ¬ OnLine V m := fun V hV h => hRV V hV ⟨m, hXm, hRm, h⟩
  let w : Point → Bool := fun V => decide (SameSide V R ℓ ∧ SameSide V Q m)
  have key : ∀ s ∈ sides ps,
      (decide (RayCrosses X Q s) = decide (RayCrosses X R s) ↔ w s.1 = w s.2) := by
    intro s hs
    have h₁ := (LoopFacts.side_mem hs).1
    have h₂ := (LoopFacts.side_mem hs).2
    have hXs : ¬ Between s.1 X s.2 := fun h => hX ⟨s, hs, Or.inr (Or.inr h)⟩
    simp only [w, decide_eq_decide]
    exact side_parity hXQ hXR hXℓ hQℓ hXm hRm hRℓ hQm (offℓ _ h₁) (offℓ _ h₂)
      (offm _ h₁) (offm _ h₂) hXs
  have hc := count_p_parity (sides ps) _ _ (fun s => w s.1) (fun s => w s.2) key
  rw [ends_count ps w] at hc
  unfold crossingCount
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  omega

/-- **A good ray through a point off finitely many straight lines.** From a point that is no
corner, a ray through a point inside a frame of three corners (`LoopFacts.simple_frame`), away
from the straight lines joining the point to the corners and from the given straight lines. -/
theorem good_ray_avoiding {ps : List Point} (h : SimpleLoop ps) {X : Point} (hX : X ∉ ps)
    (ls : List Line) : ∃ Q : Point, GoodRay ps X Q ∧ Avoid ls Q := by
  let line (V : Point) : Line := Classical.choose (collinear_of_two X V)
  have hline (V : Point) : OnLine X (line V) ∧ OnLine V (line V) :=
    Classical.choose_spec (collinear_of_two X V)
  obtain ⟨A, hA, B, -, C, -, hABC⟩ := LoopFacts.simple_frame h
  obtain ⟨Q, -, hQ⟩ := triangle_point_avoiding hABC (ls ++ ps.map line)
  have hQl {V : Point} (hV : V ∈ ps) : ¬ OnLine Q (line V) :=
    hQ (line V) (List.mem_append_right _ (List.mem_map_of_mem hV))
  refine ⟨Q, ⟨fun hXQ => hQl hA (hXQ ▸ (hline A).1), fun V hV hcol => ?_⟩,
    fun L hL => hQ L (List.mem_append_left _ hL)⟩
  obtain ⟨M, hXM, hQM, hVM⟩ := hcol
  have hVX : V ≠ X := fun e => hX (e ▸ hV)
  have he : line V = M := line_unique hVX.symm (hline V).1 (hline V).2 hXM hVM
  exact hQl hV (he ▸ hQM)

/-- **A third good ray**, off the straight line of a given one (`good_ray_avoiding`). -/
theorem third_ray {ps : List Point} (h : SimpleLoop ps) {X Q : Point} (hQ : GoodRay ps X Q) :
    ∃ P : Point, GoodRay ps X P ∧ Triangle X Q P := by
  obtain ⟨ℓ, hXℓ, hQℓ⟩ := Postulate1 X Q hQ.1
  have hX : X ∉ ps := fun hm => hQ.2 X hm ⟨ℓ, hXℓ, hQℓ, hXℓ⟩
  obtain ⟨P, hP, hPa⟩ := good_ray_avoiding h hX [ℓ]
  refine ⟨P, hP, ?_⟩
  rintro ⟨M, hXM, hQM, hPM⟩
  exact hPa ℓ List.mem_cons_self (line_unique hQ.1 hXM hQM hXℓ hQℓ ▸ hPM)

/-- **Two good rays from a point off the boundary give the same parity.** Rays not on one
straight line compare through the angle between them; rays on one straight line each compare
with a third good ray off it. The outline lemmas use this parity comparison throughout. -/
theorem parity_independent {ps : List Point} (h : SimpleLoop ps) {X Q R : Point}
    (hX : ¬ LoopBoundary ps X) (hQ : GoodRay ps X Q) (hR : GoodRay ps X R) :
    crossingCount ps X Q % 2 = crossingCount ps X R % 2 := by
  by_cases hXQR : Collinear X Q R
  · obtain ⟨P, hP, hXQP⟩ := third_ray h hQ
    have hXPR : Triangle X P R := by
      rintro ⟨M, hXM, hPM, hRM⟩
      obtain ⟨L, hXL, hQL, hRL⟩ := hXQR
      have he : L = M := line_unique hR.1 hXL hRL hXM hRM
      exact hXQP ⟨L, hXL, hQL, he ▸ hPM⟩
    exact (parity_of_angle hX hQ hP hXQP).trans (parity_of_angle hX hP hR hXPR)
  · exact parity_of_angle hX hQ hR hXQR

/-! ## A corner between its neighbours

When a corner lies between its neighbours, the two sides at it make one finite straight
line. -/

/-- With B' between A' and C', the finite straight line A'C' is made of A'B' and B'C'. -/
theorem onFiniteLine_split {A' B' C' X : Point} (habc : Between A' B' C') :
    OnFiniteLine X A' C' ↔ OnFiniteLine X A' B' ∨ OnFiniteLine X B' C' := by
  constructor
  · rintro (e | e | hX)
    · exact Or.inl (Or.inl e)
    · exact Or.inr (Or.inr (Or.inl e))
    · by_cases hXb : X = B'
      · exact Or.inl (Or.inr (Or.inl hXb))
      · rcases between_order hX habc hXb with h | h
        · exact Or.inl (Or.inr (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr (between_inner h hX)))
  · rintro ((e | e | hX) | (e | e | hX))
    · exact Or.inl e
    · exact Or.inr (Or.inr (e ▸ habc))
    · exact Or.inr (Or.inr (between_of_between_left habc hX))
    · exact Or.inr (Or.inr (e ▸ habc))
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr (between_symm
        (between_of_between_left (between_symm habc) (between_symm hX))))

section Remove

variable {a b c : Point} {rest : List Point}







end Remove

/-! ## Where two sides of a simple loop meet -/


/-- Two different sides of a simple loop meet only at ends of both. -/
theorem side_meet {ps : List Point} (h : SimpleLoop ps) {s t : Point × Point}
    (hs : s ∈ sides ps) (ht : t ∈ sides ps) (hst : s ≠ t) (X : Point) :
    OnFiniteLine X s.1 s.2 → OnFiniteLine X t.1 t.2 →
      (X = s.1 ∨ X = s.2) ∧ (X = t.1 ∨ X = t.2) := by
  rcases pairwise_mem h.2.2.2 hs ht with e | e | e
  · exact absurd e hst
  · exact e X
  · intro h₁ h₂
    exact (e X h₂ h₁).symm



end Parity

end Elements.Figures
