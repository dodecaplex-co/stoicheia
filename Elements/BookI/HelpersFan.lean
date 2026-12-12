import Elements.Figure.Basics
import Elements.BookI.Prop13
import Elements.BookI.Prop14
import Elements.BookI.Prop29
import Elements.BookI.Prop30
import Elements.BookI.Prop33
import Elements.BookI.Prop34
import Elements.BookI.Prop42
import Elements.BookI.Prop44
import Elements.BookI.Prop45
import Elements.Figure.Divisions

/-!
# Book I: companions and checked-fan division after I.45

This file holds I.45's seven approved companions (`Prop45.append`, `Prop45.sum`, `Prop45.apart`,
`Prop45.figure`, `Prop45.fan`, `Prop45.fan_boundary`, `Prop45.pair`), `Prop45.whole`, Euclid's
middle argument proved once for `Prop45.append`, and the checked fan division lemmas
(`Fitted.fan.*`, `Fitted.fan`), none of which `Prop45` itself calls; the companions are
listed in `Elements/Companions.lean`.
-/

namespace Elements.BookI

open Tacit

/-- Euclid's two parallelograms make one: the middle of his proof of I.45, from "Let the
angle KHG be added to each" to "Therefore KFLM is a parallelogram", with his letters. The
parallelograms FKHG and GHML stand on the common side GH, M across it from K, and the angle
HKF is equal to the angle GHM. Then KH is in a straight line with HM and FG with GL
[I. 29, I. 14, twice], and KFLM is a parallelogram [I. 34, I. 30, I. 33]. `Prop45.append`
uses it to add a triangle to a parallelogram already made; `Prop45` takes the same steps in
its own proof, under Euclid's sentences. -/
theorem Prop45.whole {F K H G L M : Point} (hFKHG : Parallelogram F K H G)
    (hGHML : Parallelogram G H M L) (hang : ∠ H K F = ∠ G H M)
    (hMK : OppositeSidesOf M K G H) :
    Between K H M ∧ Between F G L ∧ Parallelogram K F L M := by
  have hGHK := hFKHG.1.symm.swap_right.triangle.bac
  have hKHM := Prop14 hMK.symm (by
    rw [angle_symm hGHK.ne₁₂ hGHK.ne₂₃.symm, add_comm, ← hang,
      angle_symm hGHK.ne₂₃ hFKHG.1.1]
    exact Prop29.interior hFKHG.1.swap_left hFKHG.rotate.sameSideOf.symm)
  /- The four facts of the figure that `Prop45` proves for its own proof, under "And, since
     the straight line HG falls upon the parallels KM, FG": KM is parallel to FG, M and F lie
     on opposite sides of HG, and so do F and L, and F and L lie on one side of KM. -/
  obtain ⟨hpar', hMF, hFL, hdir⟩ : AreParallel M H G F ∧ OppositeSidesOf M F H G ∧
      OppositeSidesOf F L H G ∧ SameSideOf F L K M := by
    obtain ⟨KM, hK, hH, hM⟩ := collinear_of_between hKHM
    obtain ⟨FG, hF, hG⟩ := collinear_of_two F G
    have hFK := hFKHG.rotate.rotate.sameSideOf
    exact ⟨AreParallel.of_parallel (ne_of_between (between_symm hKHM)) hFKHG.2.2.1 hM hH hG hF
        (hFKHG.2.parallel hK hH hG hF),
      (hFK.trans_opposite hMK.symm.swap).symm,
      hFK.trans_opposite (hGHML.sameSideOf.swap.symm.trans_opposite hMK.swap).symm,
      SameSideOf.of_line (ne_of_between_ends hKHM) hK hM (same_side_trans
        (same_side_symm (hFKHG.rotate.sameSideOf.symm.sameSide hK hH))
        (same_side_symm (hGHML.rotate.sameSideOf.sameSide hH hM)))⟩
  have hFGL := Prop14 hFL (by
    rw [← Prop29.alternate hpar' hMF]
    exact Prop29.interior hGHML.2.swap_right hGHML.sameSideOf.swap)
  have hlen : ‖K F‖ = ‖M L‖ := by
    rw [len_symm, (Prop34 (A := F) (B := G) (C := K) (D := H) hFKHG).2.1,
      (Prop34 (A := G) (B := L) (C := H) (D := M) hGHML).2.1, len_symm]
  have hpar :=
    Prop30 hFKHG.1.swap_left hGHML.1.symm.swap_right hdir.triangle.acb
  exact ⟨hKHM, hFGL, hpar.swap_right, (Prop33 hpar hlen hdir).2.symm.swap_right⟩

/-- **I.45, one more triangle** (companion of I.45). Given a parallelogram KFLM in the
given rectilineal angle E, and a triangle ABC, to construct a parallelogram in the same
angle equal to KFLM and ABC together: the second half of Euclid's proof, which applies a
parallelogram equal to the triangle to a side of the first [I. 44] and shows that the two
make one. -/
theorem Prop45.append {A B C K F L M E₁ E E₂ : Point} (hKFLM : Parallelogram K F L M)
    (hang : ∠ F K M = ∠ E₁ E E₂) (hABC : Triangle A B C) (hE : Triangle E₁ E E₂) :
    ∃ K' F' L' M' : Point, Parallelogram K' F' L' M' ∧ ∠ F' K' M' = ∠ E₁ E E₂ ∧
      quadArea K' F' L' M' = quadArea K F L M + △ A B C := by
  have hFKML := hKFLM.rotate.reverse
  have hLMK := hFKML.1.symm.swap_right.triangle.bac
  obtain ⟨P, hPK, -⟩ := exists_oppositeSidesOf hLMK []
  obtain ⟨L', M', hM'P, hLMM'L', hLMM', hadded⟩ :=
    Prop44 hLMK.ne₁₂ hABC hE hPK.triangle
  obtain ⟨hKMM', hFLL', hwhole⟩ :=
    Prop45.whole hFKML hLMM'L'
      ((angle_symm hLMK.ne₂₃ hFKML.1.1).trans (CommonNotion1 hang hLMM'))
      (hM'P.trans_opposite hPK)
  exact ⟨K, F, L', M', hwhole,
    (angle_onRay_right (OnRay.of_beyond hKMM') hFKML.1.1).trans hang, by
    rw [quadArea_add_of_parallelograms hKFLM hLMM'L'.rotate.reverse hKMM' hFLL',
      hLMM'L'.quadArea_reverse_rotate, hadded]⟩

/-- **I.45, any number of triangles** (companion of I.45). To construct, in a given
rectilineal angle E, a parallelogram equal to any number of given triangles taken together,
at least one: I.42 for the first, then `Prop45.append` for each of the rest, in order. The
triangles are any triangles, each with its corners off one straight line; they need not fit
together into one figure, and the statement claims nothing of a figure. -/
theorem Prop45.sum {E₁ E E₂ : Point} (ts : List (Point × Point × Point)) (hne : ts ≠ [])
    (hts : ∀ t ∈ ts, Triangle t.1 t.2.1 t.2.2) (hE : Triangle E₁ E E₂) :
    ∃ K F L M : Point, Parallelogram K F L M ∧ ∠ F K M = ∠ E₁ E E₂ ∧
      quadArea K F L M = Magnitude.sum (ts.map fun t => △ t.1 t.2.1 t.2.2) := by
  obtain ⟨⟨A, B, C⟩, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨K, F, L, -, -, hp, hang, harea⟩ :=
    Prop42 (hts (A, B, C) List.mem_cons_self) hE
  rw [List.map_cons, Magnitude.sum, ← harea, ← hp.quadArea_reverse_rotate]
  have hp₀ : Parallelogram K F L C := hp.reverse.rotate.rotate.rotate
  have hang₀ : ∠ F K C = ∠ E₁ E E₂ := (angle_symm hp.1.1 hp.2.1.symm).trans hang
  have hts' : ∀ t ∈ rest, Triangle t.1 t.2.1 t.2.2 :=
    fun t ht => hts t (List.mem_cons_of_mem _ ht)
  clear hne hts hp hang harea
  induction rest generalizing K F L C with
  | nil => exact ⟨K, F, L, C, hp₀, hang₀, (add_zero _).symm⟩
  | cons t rs ih =>
    obtain ⟨K', F', L', M', hp', hang', harea'⟩ :=
      Prop45.append hp₀ hang₀ (hts' t List.mem_cons_self) hE
    rw [List.map_cons, Magnitude.sum, ← add_assoc, ← harea']
    exact ih M' K' F' L' hp' hang' (fun s hs => hts' s (List.mem_cons_of_mem _ hs))

/-- **I.45, for a figure given with triangles that lie apart** (companion of I.45). To
construct, in a given rectilineal angle E, a parallelogram KFLM, its angle at K equal to E,
equal to a given rectilineal figure: the figure given with a checked division into
triangles, any division of it whose triangles lie apart, no point inside two of them
(`Apart`), and "equal to the figure" meaning equal to those triangles taken together
(`Apart.area`). The figure may have a hole, touch itself at a corner, or be in more than one
piece. It is `Prop45.sum` for the figure's triangles;
lying apart is what makes their sum the figure's. The statement speaks of the division given;
that every division of the figure gives the same sum is the content theorem
(`Apart.area_eq_of_same_region`), and the figure by its outline is `Prop45`. -/
theorem Prop45.apart {E₁ E E₂ : Point} (R : Apart) (hE : Triangle E₁ E E₂) :
    ∃ K F L M : Point, Parallelogram K F L M ∧ ∠ F K M = ∠ E₁ E E₂ ∧
      quadArea K F L M = R.area :=
  Prop45.sum R.pieces R.ne R.triangle hE

/-- **I.45, for a figure with one boundary, given with triangles fitted together**
(companion of I.45). To construct, in a given rectilineal angle E, a parallelogram KFLM,
its angle at K equal to E, equal to a given rectilineal figure: the figure given with a
checked division into triangles, fitted together in a suitable order, each glued across a
side of an earlier one and meeting the earlier ones only along it (`Rectilineal`), and
"equal to the figure" meaning equal to those triangles taken together (`Rectilineal.area`). The
figure may be convex or not, and need have no corner from
which the straight lines to the others divide it. It is `Prop45.apart` for the figure's
triangles, which lie apart (`Fitted.inside_pairwise`, `Rectilineal.toApart`). As there, the
statement speaks of the division given, and every division gives the same sum
(`Apart.area_eq_of_same_region`). -/
theorem Prop45.figure {E₁ E E₂ : Point} (R : Rectilineal) (hE : Triangle E₁ E E₂) :
    ∃ K F L M : Point, Parallelogram K F L M ∧ ∠ F K M = ∠ E₁ E E₂ ∧
      quadArea K F L M = R.area :=
  Prop45.apart R.toApart hE

end Elements.BookI

namespace Elements
/-! ## Euclid's and Byrne's division, checked

Euclid's DB, drawn from the corner D of ABCD, and Oliver Byrne's two straight lines from one
corner of his figure (1847, p. 46), divide it into triangles A₀A₁A₂, A₀A₂A₃, …, A₀Aₙ₋₁Aₙ from one
corner A₀. `Fitted.fan` says when those triangles are a figure in the sense of `Fitted`: each
two neighbouring triangles lie on opposite sides of the straight line A₀Aᵢ they share, and the
angles A₁A₀A₂, …, Aₙ₋₁A₀Aₙ together are less than four right angles. Without the two
conditions the triangles from A₀ may overlap or reach outside the figure, and their sum need
not equal the area of their union: a pentagon whose second and fourth corners lie on one side
of the straight line from the first corner to the third has three triangles from the first
corner together greater than it, and the first condition fails there. `Fitted.fan` says that
the triangles fit together into one figure; that this figure is the one bounded by the
closed line A₀A₁…AₙA₀, its corners in that order, and that the triangles divide exactly its
region, is the bridge `Prop45.fan_boundary`, near the end of this file.

Its proof goes by induction along the corners, each new triangle glued to the one before it
along A₀Aᵢ. It carries the sector at A₀ swept from the ray A₀A₁, in the one orientation the
condition on neighbours fixes, in three cases as the sum of the angles so far is less than two
right angles, equal to two, or greater; the bound of four right angles does its work only in
the last. It cites I.13, so it stands here, beside I.45 and before `Prop45.fan`, which uses
it, rather than in Book Zero. The helpers before it, `Fitted.fan.<word>`, each supply one of
its steps, named in its docstring.
-/

/-- If x and y together are less than z, then x alone is less than z, being not greater than
the whole (C.N. 5). -/
theorem Fitted.fan.part {k : Kind} {x y z : Magnitude k} (h : x + y < z) : x < z := by
  by_cases hy : y = 0
  · simpa only [hy, Tacit.add_zero] using h
  · exact Tacit.lt_trans (CommonNotion5 (Magnitude.pos_of_ne_zero hy)) h

/-- "Not greater than" carries on: if x is not greater than y, nor y than z, then x is not
greater than z. -/
theorem Fitted.fan.weaken {k : Kind} {x y z : Magnitude k}
    (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  intro hzx
  rcases Tacit.lt_trichotomy x y with h | h | h
  · exact hyz (Tacit.lt_trans hzx h)
  · exact hyz (h ▸ hzx)
  · exact hxy h

/-- If x is not greater than y, and y is less than z, then x is less than z. -/
theorem Fitted.fan.bounded {k : Kind} {x y z : Magnitude k}
    (hxy : x ≤ y) (hyz : y < z) : x < z := by
  rcases Tacit.lt_trichotomy x y with h | h | h
  · exact Tacit.lt_trans h hyz
  · exact h ▸ hyz
  · exact False.elim (hxy h)

/-- Adding the same thing keeps "not greater than": if y is not greater than z, then x and y
together are not greater than x and z together. -/
theorem Fitted.fan.addition {k : Kind} (x : Magnitude k) {y z : Magnitude k}
    (hyz : y ≤ z) : x + y ≤ x + z := by
  intro h
  exact hyz (Magnitude.lt_of_add_lt_add_left h)

/-- Something added makes nothing less: x and y together are not less than x. -/
theorem Fitted.fan.growth {k : Kind} (x y : Magnitude k) : x ≤ x + y := by
  intro h
  have h' : x + y < x + 0 := by simpa only [Tacit.add_zero] using h
  exact Tacit.not_lt_zero y (Magnitude.lt_of_add_lt_add_left h')

/-- If B lies on the ray from O through A, every point of the ray from O through B
lies on it too. This carries positions along a boundary ray. -/
theorem Fitted.fan.ray {O A B Y : Point} (hY : OnRay Y O B) (hB : OnRay B O A) :
    OnRay Y O A := by
  obtain ⟨L, hO, hA, hBL⟩ := hB.2.2.1
  exact ⟨hB.1, hY.2.1, ⟨L, hO, hA, hY.onLine hO hBL⟩,
    hY.not_between hB.symm⟩

/-- If B is on the other side of OA from D, so is every point of the ray from O through B.
This carries positions along rays in the second half-plane. -/
theorem Fitted.fan.ray_opposite {O A B D Y : Point}
    (hY : OnRay Y O B) (hBD : OppositeSidesOf B D O A) :
    OppositeSidesOf Y D O A := by
  obtain ⟨L, hO, hA⟩ := Postulate1 O A hBD.1
  have hBB : SameSideOf B B O A :=
    SameSideOf.of_line hBD.1 hO hA (Tacit.same_side_refl (hBD.oppositeSides hO hA).1)
  exact (SameSideOf.of_onRay hY hBB).trans_opposite hBD

/-- A point between B and C is on C's side of OB (System E, Pasch 2): the side BC of the
triangle OBC, in `Fitted.fan.within`. -/
theorem Fitted.fan.base {O B C Y : Point} (hOBC : Triangle O B C)
    (hBYC : Between B Y C) : SameSideOf Y C O B := by
  obtain ⟨L, hO, hB⟩ := Postulate1 O B hOBC.ne₁₂
  have hY : ¬ OnLine Y L := fun hY =>
    hOBC.off_line hO hB (Tacit.on_line_of_between hBYC hB hY)
  exact SameSideOf.of_line hOBC.ne₁₂ hO hB (Tacit.pasch2 hBYC hB hY)

/-- **A point within or on the triangle OBC** lies on the finite straight line OB, or on C's
side of OB, making with OB an angle not greater than BOC. O itself, the corners and the
sides are among the cases. -/
theorem Fitted.fan.within {O B C Y : Point} (hOBC : Triangle O B C)
    (hY : OnOrInsideTriangle Y O B C) :
    OnFiniteLine Y O B ∨ (SameSideOf Y C O B ∧ ∠ B O Y ≤ ∠ B O C) := by
  have hCC : SameSideOf C C O B := by
    obtain ⟨L, hO, hB⟩ := Postulate1 O B hOBC.ne₁₂
    exact SameSideOf.of_line hOBC.ne₁₂ hO hB
      (Tacit.same_side_refl (hOBC.off_line hO hB))
  rcases hY with hY | hY | hY | hY | rfl | rfl | rfl
  · /- Within the triangle: on C's side of OB and on B's side of OC, so within the angle
       BOC, which is made up of BOY and YOC. -/
    refine Or.inr ⟨hY.2.2, ?_⟩
    rw [angle_add_of_within hY.2.2 hY.2.1.swap]
    exact fan.growth _ _
  · exact Or.inl (Or.inr (Or.inr hY))
  · /- On the side BC: on C's side of OB, and BOC is made up of BOY and YOC. -/
    refine Or.inr ⟨fan.base hOBC hY, ?_⟩
    rw [angle_add_of_between hOBC.bca hY]
    exact fan.growth _ _
  · /- On the side CO: on the ray from O through C, where the angle is BOC itself. -/
    have hYC : OnRay Y O C := OnRay.of_between (Tacit.between_symm hY)
    refine Or.inr ⟨SameSideOf.of_onRay hYC hCC, ?_⟩
    rw [angle_onRay_right hYC hOBC.ne₁₂.symm]
    exact Tacit.lt_irrefl _
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inr ⟨hCC, Tacit.lt_irrefl _⟩

/-- **The half turn.** Let AO be produced beyond O to A', let B be off the straight line AA',
and let C be on the other side of OB from A, so that the ray OC turns on from OB, away from
OA. Then OC stays on B's side of AA', B is within the angle AOC, on A's side of OC, and the
angles AOB and BOC make up AOC; or C lies on OA', and AOB and BOC make two right angles
(I.13); or C passes beyond, to the other side of AA', B is on the same side of OC as A',
and AOB and BOC make two right angles and the angle A'OC (I.13). Triple incidence places
the rays; no straight angle is measured. -/
theorem Fitted.fan.advance {O A A' B C : Point} (hAOA' : Between A O A')
    (hOAB : Triangle O A B) (hAC : OppositeSidesOf A C O B) :
    (SameSideOf B C O A ∧ SameSideOf B A O C ∧
      ∠ A O B + ∠ B O C = ∠ A O C) ∨
    (Between A O C ∧ ∠ A O B + ∠ B O C = ∟ + ∟) ∨
    (OppositeSidesOf B C O A ∧ SameSideOf B A' O C ∧
      ∠ A O B + ∠ B O C = ∟ + ∟ + ∠ A' O C) := by
  obtain ⟨L, hOL, hAL⟩ := Postulate1 O A hOAB.ne₁₂
  have hA'L : OnLine A' L := Tacit.on_line_of_between hAOA' hAL hOL
  have hBL : ¬ OnLine B L := hOAB.off_line hOL hAL
  obtain ⟨M, hOM, hBM⟩ := Postulate1 O B hOAB.ne₁₃
  have hACM := hAC.oppositeSides hOM hBM
  have hOC : O ≠ C := hAC.symm.triangle.ne₁₃
  obtain ⟨N, hON, hCN⟩ := Postulate1 O C hOC
  by_cases hCL : OnLine C L
  · /- On OA, the side condition puts C beyond O from A, on the ray through A'. -/
    have hAOA'C : SameSideOf A' C O B :=
      hAC.sameSideOf_of_between hAOA'
    have hCA' : OnRay C O A' := OnRay.of_sameSideOf hAOA'C.symm
      ⟨L, hOL, hA'L, hCL⟩ hOC.symm
    have hAOC : Between A O C := hCA'.between hAOA'
    have hACB : Triangle A C B := Triangle.of_line hAL hCL
      (Tacit.ne_of_between_ends hAOC) hBL
    exact Or.inr (Or.inl ⟨hAOC, BookI.Prop13 hAOC hACB⟩)
  by_cases hBC : SameSide B C L
  · /- In one half-plane, OB lies within AOC by Triple incidence 2. -/
    have hABN : SameSide A B N := Tacit.triple_incidence2
      hOL hOM hON hAL hBM hCN hBC hACM.2.2 hACM.2.1 hOAB.ne₁₂.symm
    have hBC' := SameSideOf.of_line hOAB.ne₁₂ hOL hAL hBC
    have hBA_OC := SameSideOf.of_line hOC hON hCN (Tacit.same_side_symm hABN)
    exact Or.inl ⟨hBC', hBA_OC, (angle_add_of_within hBC' hBA_OC).symm⟩
  · /- Across OA, the produced ray OA' lies within BOC. I.13 accounts for the
       angles from OA through OB to OA', leaving the angle A'OC. -/
    have hBC' : OppositeSidesOf B C O A :=
      OppositeSidesOf.of_line hOAB.ne₁₂ hOL hAL ⟨hBL, hCL, hBC⟩
    have hA'C : SameSideOf A' C O B := hAC.sameSideOf_of_between hAOA'
    have hBA'N : SameSide B A' N := Tacit.triple_incidence2
      hOM hOL hON hBM hA'L hCN (hA'C.sameSide hOM hBM) hBC hCL hOAB.ne₁₃.symm
    have hBA' : SameSideOf B A' O C := SameSideOf.of_line hOC hON hCN hBA'N
    have hAA'B : Triangle A A' B := Triangle.of_line hAL hA'L
      (Tacit.ne_of_between_ends hAOA') hBL
    refine Or.inr (Or.inr ⟨hBC', hBA', ?_⟩)
    rw [angle_add_of_within hA'C hBA'.symm, ← Tacit.add_assoc,
      BookI.Prop13 hAOA' hAA'B]

/-- **The position of a point round O.** There is a measure p of where each point lies
round O, starting from the ray OA and turning towards D's side of OA: nothing on the ray
OA; the angle AOY at a point Y on D's side; two right angles on the ray OA', which is AO
produced beyond O; and two right angles together with A'OY at a point Y on the other side.
The two rays are given their positions outright, so that no straight angle, and no angle
at a repeated point, is ever measured: the axioms fix the size of neither. The measure is
chosen by cases, and the proof uses only these four properties of it. -/
theorem Fitted.fan.positions {O A A' D : Point} (hAOA' : Between A O A')
    (hOAD : Triangle O A D) :
    ∃ p : Point → Angle, ∀ Y : Point,
      (OnRay Y O A → p Y = 0) ∧
      (SameSideOf Y D O A → p Y = ∠ A O Y) ∧
      (OnRay Y O A' → p Y = ∟ + ∟) ∧
      (OppositeSidesOf Y D O A → p Y = ∟ + ∟ + ∠ A' O Y) := by
  classical
  let p : Point → Angle := fun Y =>
    if SameSideOf Y D O A then ∠ A O Y
    else if OppositeSidesOf Y D O A then ∟ + ∟ + ∠ A' O Y
    else if OnRay Y O A then 0 else ∟ + ∟
  obtain ⟨L, hO, hA⟩ := Postulate1 O A hOAD.ne₁₂
  have hA' : OnLine A' L := Tacit.on_line_of_between hAOA' hA hO
  refine ⟨p, ?_⟩
  intro Y
  have hline : OnLine Y L → ¬ SameSideOf Y D O A ∧ ¬ OppositeSidesOf Y D O A := by
    intro hY
    exact ⟨fun h => Tacit.not_on_line_of_same_side (h.sameSide hO hA) hY,
      fun h => (h.oppositeSides hO hA).1 hY⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hY
    obtain ⟨hs, ho⟩ := hline (hY.onLine hO hA)
    simp only [p, ite_eq_right hs, ite_eq_right ho, ite_eq_left hY]
  · intro hY
    simp only [p, ite_eq_left hY]
  · intro hY
    obtain ⟨hs, ho⟩ := hline (hY.onLine hO hA')
    have hr : ¬ OnRay Y O A := fun h => h.2.2.2 (Tacit.between_symm (hY.between hAOA'))
    simp only [p, ite_eq_right hs, ite_eq_right ho, ite_eq_right hr]
  · intro hY
    have hs : ¬ SameSideOf Y D O A := fun h =>
      (hY.oppositeSides hO hA).2.2 (h.sameSide hO hA)
    simp only [p, ite_eq_right hs, ite_eq_left hY]

/-- Every point of the ray from O through B is at B's position, wherever B is: on D's side
of OA, on the ray OA', or on the other side. -/
theorem Fitted.fan.along {O A A' D B Y : Point} {p : Point → Angle}
    (hAOA' : Between A O A')
    (hposition : ∀ Y : Point,
      (OnRay Y O A → p Y = 0) ∧
      (SameSideOf Y D O A → p Y = ∠ A O Y) ∧
      (OnRay Y O A' → p Y = ∟ + ∟) ∧
      (OppositeSidesOf Y D O A → p Y = ∟ + ∟ + ∠ A' O Y))
    (hB : SameSideOf B D O A ∨ OnRay B O A' ∨ OppositeSidesOf B D O A)
    (hY : OnRay Y O B) : p Y = p B := by
  rcases hB with hBD | hBA' | hBD
  · rw [(hposition Y).2.1 (SameSideOf.of_onRay hY hBD), (hposition B).2.1 hBD]
    exact angle_onRay_right hY (Tacit.ne_of_between hAOA')
  · rw [(hposition Y).2.2.1 (fan.ray hY hBA'), (hposition B).2.2.1 hBA']
  · rw [(hposition Y).2.2.2 (fan.ray_opposite hY hBD), (hposition B).2.2.2 hBD,
      angle_onRay_right hY (Tacit.ne_of_between (Tacit.between_symm hAOA'))]

/-- **A step round O.** Let B be at position S, with the corner P before it behind B: on A's
side of OB when B is on D's side of OA, on D's side of OA when B is on the ray OA', and on
the same side of OB as A' when B is on the other side of OA. These are the three cases of
the running sum S: less than two right angles, exactly two, and more than two. If C is on the
other side of OB from P, and S together with the angle BOC is less than four right angles,
then C is at the position S together with BOC, and B is behind C in the same sense. In the
first case the step is the half turn from OA; in the second, OC leaves the ray OA' for the
other side; in the third, the half turn from OA', in which OC can neither come back to the
ray OA nor pass it, for the angles would make four right angles or more. That is the one
place the bound of four right angles is used. -/
theorem Fitted.fan.turn {O A A' D P B C : Point} {p : Point → Angle} {S : Angle}
    (hAOA' : Between A O A')
    (hposition : ∀ Y : Point,
      (OnRay Y O A → p Y = 0) ∧
      (SameSideOf Y D O A → p Y = ∠ A O Y) ∧
      (OnRay Y O A' → p Y = ∟ + ∟) ∧
      (OppositeSidesOf Y D O A → p Y = ∟ + ∟ + ∠ A' O Y))
    (hB : (SameSideOf B D O A ∧ SameSideOf P A O B) ∨
      (OnRay B O A' ∧ SameSideOf P D O A) ∨
      (OppositeSidesOf B D O A ∧ SameSideOf P A' O B))
    (hpB : p B = S) (hPC : OppositeSidesOf P C O B)
    (hS : S + ∠ B O C < ∟ + ∟ + (∟ + ∟)) :
    p C = S + ∠ B O C ∧
      ((SameSideOf C D O A ∧ SameSideOf B A O C) ∨
      (OnRay C O A' ∧ SameSideOf B D O A) ∨
      (OppositeSidesOf C D O A ∧ SameSideOf B A' O C)) := by
  obtain ⟨L, hOL, hAL⟩ := Postulate1 O A (Tacit.ne_of_between hAOA').symm
  have hA'L : OnLine A' L := Tacit.on_line_of_between hAOA' hAL hOL
  have hOA' : O ≠ A' := (Tacit.ne_of_between (Tacit.between_symm hAOA')).symm
  have hOBC : Triangle O B C := hPC.symm.triangle
  rcases hB with ⟨hBD, hPA⟩ | ⟨hBA', hPD⟩ | ⟨hBD, hPA'⟩
  · /- Less than two right angles: the position is the angle AOB. -/
    have hSB : S = ∠ A O B := hpB.symm.trans ((hposition B).2.1 hBD)
    have hAC : OppositeSidesOf A C O B := hPA.symm.trans_opposite hPC
    rcases fan.advance hAOA' hBD.triangle hAC with
      ⟨hBC, hBA, hsum⟩ | ⟨hAOC, hsum⟩ | ⟨hBC, hBA', hsum⟩
    · have hCD : SameSideOf C D O A := hBC.symm.trans hBD
      refine ⟨?_, Or.inl ⟨hCD, hBA⟩⟩
      rw [hSB, hsum]
      exact (hposition C).2.1 hCD
    · have hCA' : OnRay C O A' := OnRay.of_between_between hAOA' hAOC
      refine ⟨?_, Or.inr (Or.inl ⟨hCA', hBD⟩)⟩
      rw [hSB, hsum]
      exact (hposition C).2.2.1 hCA'
    · have hCD : OppositeSidesOf C D O A := (hBD.symm.trans_opposite hBC).symm
      refine ⟨?_, Or.inr (Or.inr ⟨hCD, hBA'⟩)⟩
      rw [hSB, hsum]
      exact (hposition C).2.2.2 hCD
  · /- Exactly two right angles: OB is the opposite ray from OA. -/
    have hSB : S = ∟ + ∟ := hpB.symm.trans ((hposition B).2.2.1 hBA')
    have hBL : OnLine B L := hBA'.onLine hOL hA'L
    have hPC' : OppositeSidesOf P C O A := OppositeSidesOf.of_line
      (Tacit.ne_of_between hAOA').symm hOL hAL (hPC.oppositeSides hOL hBL)
    have hCD : OppositeSidesOf C D O A := (hPD.symm.trans_opposite hPC').symm
    obtain ⟨N, hON, hCN⟩ := Postulate1 O C hOBC.ne₁₃
    have hA'N : ¬ OnLine A' N := fun h => hOBC.acb.off_line hON hCN (hBA'.onLine hON h)
    have hA'A' : SameSideOf A' A' O C := SameSideOf.of_line hOBC.ne₁₃ hON hCN
      (Tacit.same_side_refl hA'N)
    refine ⟨?_, Or.inr (Or.inr ⟨hCD, SameSideOf.of_onRay hBA' hA'A'⟩)⟩
    rw [hSB, angle_onRay_left hBA' hOBC.ne₁₃.symm]
    exact (hposition C).2.2.2 hCD
  · /- More than two right angles: measure the rest from OA produced through O. -/
    have hSB : S = ∟ + ∟ + ∠ A' O B := hpB.symm.trans ((hposition B).2.2.2 hBD)
    have hOA'B : Triangle O A' B := Triangle.of_line hOL hA'L hOA'
      (hBD.oppositeSides hOL hAL).1
    have hA'C : OppositeSidesOf A' C O B := hPA'.symm.trans_opposite hPC
    rcases fan.advance (Tacit.between_symm hAOA') hOA'B hA'C with
      ⟨hBC, hBA', hsum⟩ | ⟨_, hsum⟩ | ⟨_, _, hsum⟩
    · have hBC' : SameSideOf B C O A := SameSideOf.of_line
        (Tacit.ne_of_between hAOA').symm hOL hAL (hBC.sameSide hOL hA'L)
      have hCD : OppositeSidesOf C D O A := hBC'.symm.trans_opposite hBD
      refine ⟨?_, Or.inr (Or.inr ⟨hCD, hBA'⟩)⟩
      rw [hSB, Tacit.add_assoc, hsum]
      exact (hposition C).2.2.2 hCD
    · rw [hSB, Tacit.add_assoc, hsum] at hS
      exact False.elim (Tacit.lt_irrefl _ hS)
    · rw [hSB, Tacit.add_assoc, hsum, ← Tacit.add_assoc] at hS
      exact False.elim (Tacit.lt_irrefl _ (fan.part hS))

/-- **The new triangle lies beyond the region already swept**, save along its side OB. With
B at position S and P behind it, as in `Fitted.fan.turn`, every point within or on the
triangle OBC lies on the finite straight line OB, or is a point other than O at a position
greater than S and not greater than S together with the angle BOC. -/
theorem Fitted.fan.sweep {O A A' D P B C Y : Point} {p : Point → Angle} {S : Angle}
    (hAOA' : Between A O A')
    (hposition : ∀ Y : Point,
      (OnRay Y O A → p Y = 0) ∧
      (SameSideOf Y D O A → p Y = ∠ A O Y) ∧
      (OnRay Y O A' → p Y = ∟ + ∟) ∧
      (OppositeSidesOf Y D O A → p Y = ∟ + ∟ + ∠ A' O Y))
    (hB : (SameSideOf B D O A ∧ SameSideOf P A O B) ∨
      (OnRay B O A' ∧ SameSideOf P D O A) ∨
      (OppositeSidesOf B D O A ∧ SameSideOf P A' O B))
    (hpB : p B = S) (hPC : OppositeSidesOf P C O B)
    (hOBC : Triangle O B C) (hS : S + ∠ B O C < ∟ + ∟ + (∟ + ∟))
    (hY : OnOrInsideTriangle Y O B C) :
    OnFiniteLine Y O B ∨ (Y ≠ O ∧ S < p Y ∧ p Y ≤ S + ∠ B O C) := by
  rcases fan.within hOBC hY with hY | ⟨hYC, hBY⟩
  · exact Or.inl hY
  · /- Off OB, Y is on C's side of OB, and so on the other side from P: the step round O
       from B reaches Y at the position S together with BOY, which is greater than S,
       BOY being something, and not greater than S together with BOC. -/
    have hPY : OppositeSidesOf P Y O B := (hYC.trans_opposite hPC.symm).symm
    have hSY : S + ∠ B O Y ≤ S + ∠ B O C := fan.addition S hBY
    obtain ⟨hpY, _⟩ := fan.turn hAOA' hposition hB hpB hPY (fan.bounded hSY hS)
    refine Or.inr ⟨hYC.triangle.ne₁₃.symm, ?_, ?_⟩
    · rw [hpY]
      exact CommonNotion5 hYC.triangle.bac.angle_pos
    · rw [hpY]
      exact hSY

/-- **Euclid's and Oliver Byrne's division is a figure, when it is checked.** A figure given
by its corners A₀, A₁, A₂, …, Aₙ, the list `ps` being A₃, …, Aₙ, and divided by the straight
lines from A₀ into the triangles A₀A₁A₂, A₀A₂A₃, …, A₀Aₙ₋₁Aₙ, one on each side
`segments (A₁ :: A₂ :: ps)`. Suppose each is a triangle; each two neighbouring triangles,
A₀Aᵢ₋₁Aᵢ and A₀AᵢAᵢ₊₁, lie on opposite sides of the straight line A₀Aᵢ they share, that is,
Aᵢ₋₁ and Aᵢ₊₁ are on opposite sides of it (one condition for each of
`triples (A₁ :: A₂ :: ps)`); and the angles A₁A₀A₂, A₂A₀A₃, …, Aₙ₋₁A₀Aₙ at A₀ together are
less than four right angles. Then those triangles, in that order, are fitted together into
one figure: each is laid across the straight line A₀Aᵢ against the one before it, and meets
the earlier ones only along that straight line. The figure they make is the figure with
corners A₀, A₁, …, Aₙ in order round it: its boundary is the closed line A₀A₁…AₙA₀
(`Prop45.fan_boundary`, near the end of this file).

The two conditions are what make the triangles turn one way round A₀ and not come round on
themselves, so that they do not overlap. Euclid's ABCD, divided from D by DB, is the figure
with corners D, A, B, C: A and C are on opposite sides of DB, and the two angles at D,
each less than two right angles, are together less than four. -/
theorem Fitted.fan {A₀ A₁ A₂ : Point} {ps : List Point}
    (htri : ∀ s ∈ segments (A₁ :: A₂ :: ps), Triangle A₀ s.1 s.2)
    (hopp : ∀ t ∈ triples (A₁ :: A₂ :: ps), OppositeSidesOf t.1 t.2.2 A₀ t.2.1)
    (hA₀ : Magnitude.sum ((segments (A₁ :: A₂ :: ps)).map fun s => ∠ s.1 A₀ s.2) <
      ∟ + ∟ + (∟ + ∟)) :
    Fitted ((segments (A₁ :: A₂ :: ps)).map fun s => (A₀, s.1, s.2)) := by
  have hA₀A₁A₂ : Triangle A₀ A₁ A₂ := htri (A₁, A₂) (List.mem_cons_self ..)
  cases ps with
  | nil =>
    /- One triangle, A₀A₁A₂, is a figure. -/
    exact Fitted.single hA₀A₁A₂
  | cons C rest =>
    /- Produce A₁A₀ beyond A₀ to A₁', and measure the position of each point round A₀
       from the ray A₀A₁, turning towards A₂'s side (`Fitted.fan.positions`). -/
    obtain ⟨A₁', hA₁A₀A₁'⟩ := produce hA₀A₁A₂.ne₁₂.symm
    obtain ⟨p, hposition⟩ := fan.positions hA₁A₀A₁' hA₀A₁A₂
    /- The induction along the corners. Carry the triangles already fitted, `acc`; the
       last corner reached, B, at position S, the sum of their angles at A₀; and the
       corner P before it. Each point of the earlier triangles is A₀, or at a position
       not greater than S: it lies in the sector swept from the ray A₀A₁ to the ray A₀B,
       which is the closed angle A₁A₀B while S is less than two right angles, the closed
       half-plane on A₂'s side of A₁A₁' when S is two, and that half-plane together
       with the closed angle A₁'A₀B when S is more. P is behind B, and so fixes the side
       of A₀B on which the next corner lies. -/
    have step : ∀ (rest : List Point) (P B : Point)
        (acc : List (Point × Point × Point)) (S : Angle),
        Fitted acc → (A₀, P, B) ∈ acc →
        ((SameSideOf B A₂ A₀ A₁ ∧ SameSideOf P A₁ A₀ B) ∨
          (OnRay B A₀ A₁' ∧ SameSideOf P A₂ A₀ A₁) ∨
          (OppositeSidesOf B A₂ A₀ A₁ ∧ SameSideOf P A₁' A₀ B)) →
        p B = S →
        (∀ t ∈ acc, ∀ Y : Point, OnOrInsideTriangle Y t.1 t.2.1 t.2.2 →
          Y = A₀ ∨ p Y ≤ S) →
        (∀ s ∈ segments (B :: rest), Triangle A₀ s.1 s.2) →
        (∀ t ∈ triples (P :: B :: rest), OppositeSidesOf t.1 t.2.2 A₀ t.2.1) →
        S + Magnitude.sum ((segments (B :: rest)).map fun s => ∠ s.1 A₀ s.2) <
          ∟ + ∟ + (∟ + ∟) →
        Fitted (acc ++ (segments (B :: rest)).map fun s => (A₀, s.1, s.2)) := by
      intro rest
      induction rest with
      | nil =>
        /- No corner is left: the triangles fitted so far are the figure. -/
        intro _ B acc _ hacc _ _ _ _ _ _ _
        simpa only [segments, List.map, List.append_nil] using hacc
      | cons C rest ih =>
        intro P B acc S hacc hPB hB hpB hregion htri hopp hbound
        have hA₀BC : Triangle A₀ B C := htri (B, C) (List.mem_cons_self ..)
        have hPC : OppositeSidesOf P C A₀ B := hopp (P, B, C) (List.mem_cons_self ..)
        have hremaining : S + ∠ B A₀ C +
            Magnitude.sum ((segments (C :: rest)).map fun s => ∠ s.1 A₀ s.2) <
            ∟ + ∟ + (∟ + ∟) := by
          rw [Tacit.add_assoc]
          exact hbound
        have hSC : S + ∠ B A₀ C < ∟ + ∟ + (∟ + ∟) := fan.part hremaining
        obtain ⟨hpC, hC⟩ := fan.turn hA₁A₀A₁' hposition hB hpB hPC hSC
        /- The new triangle A₀BC meets the earlier ones only along A₀B: a point of
           it off the finite straight line A₀B is at a position greater than S
           (`Fitted.fan.sweep`, where the bound of four right angles does its work),
           while a point of an earlier triangle is A₀ or at a position not greater
           than S. -/
        have hmeet : ∀ Y : Point, OnOrInsideTriangle Y A₀ B C →
            ∀ t ∈ acc, OnOrInsideTriangle Y t.1 t.2.1 t.2.2 → OnFiniteLine Y A₀ B := by
          intro Y hY t ht hYt
          rcases fan.sweep hA₁A₀A₁' hposition hB hpB hPC hA₀BC hSC hY with
            hYB | ⟨hYA₀, hSY, _⟩
          · exact hYB
          · rcases hregion t ht Y hYt with hYA₀' | hYS
            · exact False.elim (hYA₀ hYA₀')
            · exact False.elim (hYS hSY)
        /- So A₀BC is glued to A₀PB along A₀B, C being on the other side of A₀B from
           P by the condition on neighbours. -/
        have hglue : Fitted (acc ++ [(A₀, B, C)]) :=
          Fitted.glue hacc hPB (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
            hPC.symm hmeet
        /- The region grows to the position of C. Old points keep their bound as S
           increases; on A₀B the position is S; the rest of the new triangle is at a
           position not greater than S together with the angle BA₀C. -/
        have hregion' : ∀ t ∈ acc ++ [(A₀, B, C)], ∀ Y : Point,
            OnOrInsideTriangle Y t.1 t.2.1 t.2.2 → Y = A₀ ∨ p Y ≤ S + ∠ B A₀ C := by
          intro t ht Y hY
          rcases List.mem_append.mp ht with ht | ht
          · rcases hregion t ht Y hY with hYA₀ | hYS
            · exact Or.inl hYA₀
            · exact Or.inr (fan.weaken hYS (fan.growth _ _))
          · rw [List.mem_singleton] at ht
            subst t
            rcases fan.sweep hA₁A₀A₁' hposition hB hpB hPC hA₀BC hSC hY with
              hYB | ⟨_, _, hYS⟩
            · rcases hYB with rfl | rfl | hA₀YB
              · exact Or.inl rfl
              · exact Or.inr (hpB ▸ fan.growth S (∠ Y A₀ C))
              · have hpY : p Y = S :=
                  (fan.along hA₁A₀A₁' hposition (Or.imp And.left (Or.imp And.left And.left) hB)
                    (OnRay.of_between hA₀YB)).trans hpB
                exact Or.inr (hpY ▸ fan.growth S (∠ B A₀ C))
            · exact Or.inr hYS
        have hnext := ih B C (acc ++ [(A₀, B, C)]) (S + ∠ B A₀ C) hglue
          (List.mem_append.mpr (Or.inr (List.mem_singleton_self _))) hC hpC hregion'
          (fun s hs => htri s (List.mem_cons_of_mem _ hs))
          (fun t ht => hopp t (List.mem_cons_of_mem _ ht)) hremaining
        simpa only [segments, List.map, List.append_assoc, List.cons_append,
          List.nil_append] using hnext
    /- The first triangle A₀A₁A₂ lies within the closed angle A₁A₀A₂, the region of
       positions not greater than the angle A₁A₀A₂, at which A₂ lies; A₁, on its own
       side of A₀A₂, is behind A₂. -/
    obtain ⟨L, hA₀L, hA₁L⟩ := Postulate1 A₀ A₁ hA₀A₁A₂.ne₁₂
    obtain ⟨M, hA₀M, hA₂M⟩ := Postulate1 A₀ A₂ hA₀A₁A₂.ne₁₃
    have hA₂A₂ : SameSideOf A₂ A₂ A₀ A₁ := SameSideOf.of_line
      hA₀A₁A₂.ne₁₂ hA₀L hA₁L (Tacit.same_side_refl (hA₀A₁A₂.off_line hA₀L hA₁L))
    have hA₁A₁ : SameSideOf A₁ A₁ A₀ A₂ := SameSideOf.of_line
      hA₀A₁A₂.ne₁₃ hA₀M hA₂M (Tacit.same_side_refl (hA₀A₁A₂.acb.off_line hA₀M hA₂M))
    have hfirst : ∀ t ∈ [(A₀, A₁, A₂)], ∀ Y : Point,
        OnOrInsideTriangle Y t.1 t.2.1 t.2.2 → Y = A₀ ∨ p Y ≤ ∠ A₁ A₀ A₂ := by
      intro t ht Y hY
      rw [List.mem_singleton] at ht
      subst t
      rcases fan.within hA₀A₁A₂ hY with hYA₁ | ⟨hYA₂, hYangle⟩
      · rcases hYA₁ with rfl | rfl | hA₀YA₁
        · exact Or.inl rfl
        · rw [(hposition Y).1 (OnRay.self hA₀A₁A₂.ne₁₂)]
          exact Or.inr (Tacit.not_lt_zero _)
        · rw [(hposition Y).1 (OnRay.of_between hA₀YA₁)]
          exact Or.inr (Tacit.not_lt_zero _)
      · rw [(hposition Y).2.1 hYA₂]
        exact Or.inr hYangle
    exact step (C :: rest) A₁ A₂ [(A₀, A₁, A₂)] (∠ A₁ A₀ A₂)
      (Fitted.single hA₀A₁A₂) (List.mem_singleton_self _) (Or.inl ⟨hA₂A₂, hA₁A₁⟩)
      ((hposition A₂).2.1 hA₂A₂) hfirst
      (fun s hs => htri s (List.mem_cons_of_mem _ hs)) hopp hA₀

end Elements

namespace Elements.BookI

open Tacit

open Elements.Figures

/-- **I.45, for a figure divided from one corner** (companion of I.45), as Euclid and Oliver
Byrne divide it. A figure with corners A₀, A₁, A₂, …, Aₙ, the list `ps` being A₃, …, Aₙ
(empty for a triangle), divided by the straight lines from A₀ into the triangles A₀A₁A₂,
A₀A₂A₃, …, A₀Aₙ₋₁Aₙ, one on each side `segments (A₁ :: A₂ :: ps)`. The division is checked:
each piece is a triangle; each two neighbouring triangles A₀Aᵢ₋₁Aᵢ and A₀AᵢAᵢ₊₁ lie on
opposite sides of the straight line A₀Aᵢ they share (one condition for each of
`triples (A₁ :: A₂ :: ps)`); and the angles A₁A₀A₂, …, Aₙ₋₁A₀Aₙ together are less than four
right angles. Then those triangles, in that order, are fitted together into one figure
(`Fitted.fan`); and, given a rectilineal angle E, there is a parallelogram KFLM, its angle
at K equal to E, equal to that figure, that is, to the triangles taken together. The figure
is the one with corners A₀, A₁, …, Aₙ in order round it, bounded by that closed line
(`Prop45.fan_boundary`), and the triangles' sum is its area, the same for every division of
it (`area_eq`).

The first conclusion is what the two conditions are for: without them the triangles from
A₀ may overlap, and need not be fitted. The parallelogram alone would follow from each
piece being a triangle, by `Prop45.sum`.

Euclid's ABCD with DB joined is the figure with corners D, A, B, C, its triangles DAB and
DBC: A and C lie on opposite sides of DB. Byrne's figure has its corners listed from its
re-entrant corner, from which both his straight lines are drawn. -/
theorem Prop45.fan {A₀ A₁ A₂ E₁ E E₂ : Point} {ps : List Point}
    (htri : ∀ s ∈ segments (A₁ :: A₂ :: ps), Triangle A₀ s.1 s.2)
    (hopp : ∀ t ∈ triples (A₁ :: A₂ :: ps), OppositeSidesOf t.1 t.2.2 A₀ t.2.1)
    (hA₀ : Magnitude.sum ((segments (A₁ :: A₂ :: ps)).map fun s => ∠ s.1 A₀ s.2) <
      ∟ + ∟ + (∟ + ∟))
    (hE : Triangle E₁ E E₂) :
    ∃ R : Rectilineal,
      R.pieces = (segments (A₁ :: A₂ :: ps)).map (fun s => (A₀, s.1, s.2)) ∧
      ∃ K F L M : Point, Parallelogram K F L M ∧ ∠ F K M = ∠ E₁ E E₂ ∧
        quadArea K F L M = R.area :=
  ⟨⟨_, Fitted.fan htri hopp hA₀⟩, rfl, Prop45.figure _ hE⟩

/-- **The checked fan's figure is bounded by its corners in order** (a bridge beside I.45).
Take the triangles from one corner O to the sides of the chain A, B, then further corners,
checked as in `Fitted.fan`: each a triangle, neighbours on opposite sides of the straight
line from O they share, and the angles at O together less than four right angles. Then the
closed line from O through A, B and the further corners in order, and back to O, is the one
contour of an outline, and the fan's triangles, which lie apart, divide exactly its region.
It cites I.13 through `Fitted.fan`, so it stands beside I.45, not in Book Zero. -/
theorem Prop45.fan_boundary {O A B : Point} {ps : List Point}
    (htri : ∀ s ∈ segments (A :: B :: ps), Triangle O s.1 s.2)
    (hopp : ∀ t ∈ triples (A :: B :: ps),
      OppositeSidesOf t.1 t.2.2 O t.2.1)
    (hang : Magnitude.sum ((segments (A :: B :: ps)).map
      fun s => ∠ s.1 O s.2) < ∟ + ∟ + (∟ + ∟)) :
    ∃ F : Outline, F.loops = [O :: A :: B :: ps] ∧
      ∃ R : Apart,
        R.pieces = (segments (A :: B :: ps)).map (fun s => (O, s.1, s.2)) ∧
        Divides F.Region R := by
  have hfit := Fitted.fan htri hopp hang
  have sym {X U V : Point} : OnFiniteLine X U V → OnFiniteLine X V U :=
    (·.elim (Or.inr ∘ Or.inl) (·.elim Or.inl (Or.inr ∘ Or.inr ∘ between_symm)))
  have ofCol {X U V : Point} (h : OnFiniteLine X U V) : Collinear U V X :=
    (collinear_of_two U V).imp fun _ ⟨a, b⟩ => ⟨a, b, LoopFacts.onFiniteLine_onLine h a b⟩
  have mp {U V W : Point} (h : Triangle U V W) (X)
      (a : OnFiniteLine X U V) (b : OnFiniteLine X V W) :=
    let e := h.bac.side_lines_meet (ofCol (sym a)) (ofCol b)
    (⟨Or.inr e, Or.inl e⟩ : (X = U ∨ X = V) ∧ (X = V ∨ X = W))
  have triReg {U V W : Point} (hT : Triangle U V W) :
      SimpleLoop [U, V, W] ∧ ∀ X, LoopRegion [U, V, W] X ↔ OnOrInsideTriangle X U V W := by
    obtain ⟨P, hPc, hPr, -⟩ := triangle_cell hT
    have hs : SimpleLoop [U, V, W] :=
      ⟨by simp, by simp [hT.ne₁₂, hT.ne₁₃, hT.ne₂₃],
        by simp [sides, segments, hT.ne₁₂, hT.ne₂₃, hT.ne₁₃.symm], by
        simpa [sides, segments] using
          ⟨⟨mp hT, fun X a b => (mp hT.cab X b a).symm⟩, mp hT.bca⟩⟩
    have hfw X := loop_in_convex hs
      (fun _ hV => Extreme.corner_region P.convex (hPc ▸ hV)) (X := X)
    obtain ⟨Y₀, hY₀, -⟩ := CoverFacts.boundary_filled (singleOutline [U, V, W] hs)
      ⟨_, List.mem_singleton_self _, OutlineFacts.vertex_boundary List.mem_cons_self⟩
      [] (by simp)
    have hY₀i : LoopInside [U, V, W] Y₀ := Classical.byContradiction fun h => by
      simp [Outline.Inside, Outline.depth, singleOutline, h] at hY₀
    exact ⟨hs, fun X => ⟨fun h => (hPr X).mp (hfw X h), fun hX =>
      (Classical.em _).elim Or.inl fun hXb => Or.inr
        ((CoverFacts.cell_loop_constant hs (fun _ hM => hPc ▸ Arrangement.core_off_boundary hM)
          ((hPr X).mpr hX) (hfw Y₀ (Or.inr hY₀i)) hXb hY₀i.1).mpr hY₀i)⟩⟩
  have main : ∀ {l}, Fitted l → ∀ cs, l = (segments cs).map (fun s => (O, s.1, s.2)) →
      SimpleLoop (O :: cs) ∧ ∀ X, LoopRegion (O :: cs) X ↔ Covers l X := by
    intro l hf
    induction hf with
    | single h =>
      intro cs he
      rcases cs with _ | ⟨A, _ | ⟨B, _ | _⟩⟩ <;> simp [segments] at he
      rcases he with ⟨rfl, rfl, rfl⟩
      simpa [Covers] using triReg h
    | @glue early _ P Q' _ Z' hps _ _ hX hmeet ih =>
      intro cs he
      obtain ⟨cs1, Z, rfl⟩ := split_last cs fun e => by simp [e, segments] at he
      obtain ⟨rs, Y, rfl⟩ := split_last cs1 fun e => by simp [e, segments] at he
      rw [List.append_assoc, List.singleton_append, segments_join, List.map_append] at he
      rcases (by simpa [segments] using he.symm : _ ∧ O = P ∧ Y = Q' ∧ Z = Z') with
        ⟨he1, rfl, rfl, rfl⟩
      obtain ⟨hs, hr⟩ := ih (rs ++ [Y]) he1.symm
      obtain ⟨hTs, hTr⟩ := triReg hX.triangle
      let c1 := O :: rs ++ [Y]
      let c2 := c1 ++ [Z]
      have hs1 : sides c1 = segments c1 ++ [(Y, O)] := by
        simpa [sides, segments, c1] using segments_join (O :: rs) [O] Y
      have hs2 : sides c2 = segments c1 ++ [(Y, Z), (Z, O)] := by
        simpa [sides, segments, c1, c2] using segments_join (O :: rs) [Z, O] Y
      have hside2 {s} (h : s ∈ sides c2) : s ∈ sides c1 ∨ s ∈ sides [O, Y, Z] :=
        (List.mem_append.mp (hs2 ▸ h)).imp (hs1 ▸ List.mem_append_left _) (List.mem_cons_of_mem _)
      have hcb {X} : LoopBoundary c2 X → LoopBoundary c1 X ∨ LoopBoundary [O, Y, Z] X :=
        fun ⟨s, h, hX⟩ => (hside2 h).imp (⟨s, ·, hX⟩) (⟨s, ·, hX⟩)
      have hs' : SimpleLoop c2 :=
        ⟨by simp [c1, c2], List.nodup_append.mpr ⟨hs.2.1, by simp,
            fun _ ha _ hb e =>
              let ⟨s, hs', hZs⟩ := (hr Z).mp
                (Or.inl (OutlineFacts.vertex_boundary (List.mem_singleton.mp hb ▸ e ▸ ha)))
              hX.triangle (ofCol (hmeet Z (by simp [OnOrInsideTriangle]) s hs' hZs))⟩,
          fun s h => (hside2 h).elim (hs.2.2.1 s) (hTs.2.2.1 s), by
          have hpw := List.pairwise_append.mp (hs1 ▸ hs.2.2.2)
          refine hs2 ▸ List.pairwise_append.mpr
            ⟨hpw.1, by simpa using mp hX.triangle.bca, fun s hsm t htm X hXs hXt => ?_⟩
          obtain ⟨u, hu, hXu⟩ := (hr X).mp (Or.inl ⟨s, hs1 ▸ List.mem_append_left _ hsm, hXs⟩)
          have hXOY := hmeet X ((hTr X).mp (Or.inl ⟨t, List.mem_cons_of_mem _ htm, hXt⟩)) u hu hXu
          refine ⟨(hpw.2.2 s hsm (Y, O) List.mem_cons_self X hXs (sym hXOY)).1, ?_⟩
          rcases (by simpa using htm : t = (Y, Z) ∨ t = (Z, O)) with rfl | rfl
          · exact Or.inl (hX.triangle.bac.side_lines_meet (ofCol (sym hXOY)) (ofCol hXt))
          · exact Or.inr (hX.triangle.side_lines_meet (ofCol hXOY) (ofCol (sym hXt)))⟩
      have hno X (hXb : ¬ LoopBoundary c2 X) (hOY : ¬ OnFiniteLine X O Y) :
          LoopInside c2 X ↔ Covers early X ∨ OnOrInsideTriangle X O Y Z := by
        have hXb1 : ¬ LoopBoundary c1 X := fun ⟨s, h, hX⟩ => by
          have := fun h => hXb ⟨s, hs2 ▸ List.mem_append_left _ h, hX⟩
          grind [sym hX]
        have hXb2 : ¬ LoopBoundary [O, Y, Z] X := fun ⟨s, h, hX⟩ => by
          have := fun h => hXb ⟨s, hs2 ▸ List.mem_append_right _ h, hX⟩
          grind [sides, segments]
        obtain ⟨R₀, hR₀, -⟩ := Parity.good_ray_avoiding hs'
          (hXb ∘ OutlineFacts.vertex_boundary) []
        have hmod : crossingCount c2 X R₀ % 2 =
            (crossingCount c1 X R₀ + crossingCount [O, Y, Z] X R₀) % 2 := by
          have hsym : RayCrosses X R₀ (Y, O) ↔ RayCrosses X R₀ (O, Y) :=
            exists_congr fun _ => and_congr_right fun _ => ⟨between_symm, between_symm⟩
          simp only [crossingCount, hs1, hs2,
            show sides [O, Y, Z] = (O, Y) :: [(Y, Z), (Z, O)] from rfl,
            List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
          by_cases h1 : RayCrosses X R₀ (O, Y) <;> simp [h1, hsym] <;> omega
        have := OutlineFacts.inside_iff hs hXb1 ⟨hR₀.1, fun V hV => hR₀.2 V (by grind)⟩
        have := OutlineFacts.inside_iff hTs hXb2
          ⟨hR₀.1, fun V hV => hR₀.2 V (by grind)⟩
        have : ¬ (Covers early X ∧ OnOrInsideTriangle X O Y Z) :=
          fun ⟨⟨s, hs', hXs⟩, h2⟩ => hOY (hmeet X h2 s hs' hXs)
        rw [OutlineFacts.inside_iff hs' hXb hR₀, hmod]
        grind [LoopRegion, hr X, hTr X]
      refine ⟨hs', fun X =>
        (?_ : LoopRegion c2 X ↔ Covers early X ∨ OnOrInsideTriangle X O Y Z).trans
          (by simp [Covers])⟩
      by_cases hXb : LoopBoundary c2 X
      · exact ⟨fun _ => (hcb hXb).imp (fun h => (hr X).mp (Or.inl h))
          (fun h => (hTr X).mp (Or.inl h)), fun _ => Or.inl hXb⟩
      · by_cases hOY : OnFiniteLine X O Y
        · have hXO := (hTr X).mp (Or.inl ⟨(O, Y), List.mem_cons_self, hOY⟩)
          refine ⟨fun _ => Or.inr hXO, fun _ => Or.inr ?_⟩
          obtain ⟨Q, hQc, hQr, -⟩ := triangle_cell hX.triangle
          have hoff M (hM : Q.Core M) : ¬ LoopBoundary c2 M := fun h =>
            (hcb h).elim (fun h => let ⟨u, hu, hMu⟩ := (hr M).mp (Or.inl h)
              Arrangement.core_off_boundary hM ⟨(O, Y), hQc ▸ List.mem_cons_self,
                hmeet M ((hQr M).mp (Tiling.core_region hM)) u hu hMu⟩)
              (hQc ▸ Arrangement.core_off_boundary hM)
          obtain ⟨P₀, -, hP⟩ := CellFacts.core_point_avoiding Q.convex []
          exact (CoverFacts.cell_loop_constant hs' hoff ((hQr X).mpr hXO)
            (Tiling.core_region hP) hXb (hoff P₀ hP)).mpr
            ((hno P₀ (hoff P₀ hP) fun h =>
              Arrangement.core_off_boundary hP ⟨(O, Y), hQc ▸ List.mem_cons_self, h⟩).mpr
              (Or.inr ((hQr P₀).mp (Tiling.core_region hP))))
        · simpa [LoopRegion, hXb] using hno X hXb hOY
  obtain ⟨hs, hr⟩ := main hfit (A :: B :: ps) rfl
  refine ⟨singleOutline _ hs, rfl, Rectilineal.toApart ⟨_, hfit⟩, rfl,
    fun X => (hr X).symm.trans ?_⟩
  unfold Outline.Region Outline.Inside Outline.Boundary Outline.depth singleOutline LoopRegion
  by_cases hi : LoopInside (O :: A :: B :: ps) X <;> first | simp [hi, hi.1] | simp [hi]

/-- **I.45, pair** (companion of I.45). In a given rectilineal angle, construct a
parallelogram equal to the sum of the triangles ABD and DBC. The triangles may overlap;
this is the two-triangle area-sum form of `Prop45`, whose given figure is an outline.
Here the construction is `Prop45.sum` for the list of the two triangles. -/
theorem Prop45.pair {A B C D E₁ E E₂ : Point} (hABD : Triangle A B D) (hDBC : Triangle D B C)
    (hE : Triangle E₁ E E₂) :
    ∃ K F L M : Point, Parallelogram K F L M ∧ ∠ F K M = ∠ E₁ E E₂ ∧
      quadArea K F L M = △ A B D + △ D B C := by
  obtain ⟨K, F, L, M, hp, hang, harea⟩ := Prop45.sum [(A, B, D), (D, B, C)]
    (List.cons_ne_nil _ _) (by simp [hABD, hDBC]) hE
  exact ⟨K, F, L, M, hp, hang, by
    simpa only [List.map, Magnitude.sum, add_zero] using harea⟩

end Elements.BookI
