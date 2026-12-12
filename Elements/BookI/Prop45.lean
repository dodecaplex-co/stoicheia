import Elements.Figure.Basics
import Elements.BookI.Prop14
import Elements.BookI.Prop29
import Elements.BookI.Prop30
import Elements.BookI.Prop33
import Elements.BookI.Prop34
import Elements.BookI.Prop42
import Elements.BookI.Prop44
import Elements.Figure.Divisions

/-!
# Book I, Proposition 45

Euclid's text, in Heath's translation: [`heath/I/45.md`](../../heath/I/45.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out, but for DB, which the Lean does not join.

`Prop45` takes the given rectilineal figure by its outline alone (`Outline`). Book Zero
supplies a division into triangles that do not overlap, no point inside two of them
(`division_exists`). I.42 constructs
the parallelogram for the first triangle, and I.44 applies one for each next triangle,
as Oliver Byrne draws it for three (1847, p. 46). Under Euclid's sentences, the proof carries
out his middle argument that each pair of parallelograms makes one; their areas add, and `area_eq`
identifies the division's sum with the outline's area. A triangle needs I.42 alone;
more sides repeat Euclid's second step.

The companions keep the construction for other ways of giving its input:

* `Prop45.append` is the second step, adding one triangle to a parallelogram already made.
* `Prop45.sum` repeats it for any nonempty list of triangles, which need not fit together.
* `Prop45.apart` takes a figure given with a checked division into triangles that lie apart.
* `Prop45.figure` takes a figure with one boundary, given with a checked division into
  triangles fitted together.
* `Prop45.fan` checks the division from one corner that Euclid and Byrne draw.
* `Prop45.pair` keeps the former two-triangle area-sum statement: ABD and DBC may overlap.

The bridge `Prop45.fan_boundary` joins the checked fan to the outline: its triangles
divide exactly the figure bounded by the closed line through its corners in order.
Every figure given with triangles that lie apart also has an outline with exactly their
region (`apart_has_outline`). The content theorem `Apart.area_eq_of_same_region`, after
David Hilbert, proves that every division gives the same area.
-/

namespace Elements.BookI

open Tacit

private theorem Prop45.whole_geom {F K H G L M : Point} (h1 : Parallelogram F K H G)
    (h2 : Parallelogram G H M L) (hMK : OppositeSidesOf M K G H) (hKHM : Between K H M) :
    AreParallel M H G F ∧ OppositeSidesOf M F H G ∧
      OppositeSidesOf F L H G ∧ SameSideOf F L K M := by
  obtain ⟨KM, hK, hH, hM⟩ := collinear_of_between hKHM
  obtain ⟨FG, hF, hG⟩ := collinear_of_two F G
  have hFK := h1.rotate.rotate.sameSideOf
  exact ⟨AreParallel.of_parallel (ne_of_between (between_symm hKHM)) h1.2.2.1 hM hH hG hF
      (h1.2.parallel hK hH hG hF),
    (hFK.trans_opposite hMK.symm.swap).symm,
    hFK.trans_opposite (h2.sameSideOf.swap.symm.trans_opposite hMK.swap).symm,
    SameSideOf.of_line (ne_of_between_ends hKHM) hK hM (same_side_trans
      (same_side_symm (h1.rotate.sameSideOf.symm.sameSide hK hH))
      (same_side_symm (h2.rotate.sameSideOf.sameSide hH hM)))⟩

/-! ## A figure given by its outline

Euclid's "given rectilineal figure", given by its boundary alone, in the words of
`Foundations/Figures.lean`: an `Outline`, with no division or area supplied. Book Zero proves
that every outline has a division into triangles that lie apart (`division_exists`), and
that every division gives one sum, the figure's area (`Outline.area`, `area_eq`, from the content
theorem `Apart.area_eq_of_same_region`). So I.45 holds for every such figure (`Prop45`): divide it,
construct the first parallelogram by I.42, add each further triangle by I.44 and Euclid's
argument that the two parallelograms make one, and identify their sum with the figure's area
by `area_eq`. The bridge `Prop45.fan_boundary`, in `HelpersFan.lean`, after this theorem,
joins Euclid's and Byrne's checked fan to the outline through its corners. -/

open Elements.Figures

/-- To construct, in a given rectilineal angle, a parallelogram equal to a given rectilineal figure. -/
theorem Prop45 {E₁ E E₂ : Point} (F : Outline)
    (hE : Triangle E₁ E E₂) :
    ∃ K P L M : Point, Parallelogram K P L M ∧
      ∠ P K M = ∠ E₁ E E₂ ∧ quadArea K P L M = F.area := by
  -- Let ABCD be the given rectilineal figure and E the given rectilineal angle; thus it is
  -- required to construct, in the given angle E, a parallelogram equal to the rectilineal
  -- figure ABCD.
  -- Let DB be joined, and let the parallelogram FH be constructed equal to the triangle ABD,
  -- in the angle HKF which is equal to E; [I. 42] let the parallelogram GM equal to the
  -- triangle DBC be applied to the straight line GH, in the angle GHM which is equal to
  -- E. [I. 44]
  /- The Lean joins no DB. Book Zero divides the given outline into triangles
     that lie apart (`division_exists`); I.42 constructs the first parallelogram,
     and I.44 adds one for each next triangle. -/
  obtain ⟨R, hR⟩ := division_exists F
  obtain ⟨⟨A, B, C⟩, rest, h⟩ := List.exists_cons_of_ne_nil R.ne
  obtain ⟨K, P, L, -, -, hp, hang, harea⟩ :=
    Prop42 ((h ▸ R.triangle) (A, B, C) List.mem_cons_self) hE
  rw [area_eq F R hR, Apart.area, h, List.map_cons, Magnitude.sum]
  rw [← harea, ← hp.quadArea_reverse_rotate]
  have hp₀ : Parallelogram K P L C := hp.reverse.rotate.rotate.rotate
  have hang₀ : ∠ P K C = ∠ E₁ E E₂ := (angle_symm hp.1.1 hp.2.1.symm).trans hang
  have hts : ∀ t ∈ rest, Triangle t.1 t.2.1 t.2.2 :=
    fun t ht => (h ▸ R.triangle) t (List.mem_cons_of_mem _ ht)
  clear h hp hang harea
  induction rest generalizing L C with
  | nil => exact ⟨K, P, L, C, hp₀, hang₀, (add_zero _).symm⟩
  | cons t rs ih =>
    have hPKML := hp₀.rotate.reverse
    have hLMK := hPKML.1.symm.swap_right.triangle.bac
    obtain ⟨Q, hQK, -⟩ := exists_oppositeSidesOf hLMK []
    obtain ⟨L', M', hM'Q, hLMM'L', hLMM', hadded⟩ :=
      Prop44 hLMK.ne₁₂ (hts t List.mem_cons_self) hE hQK.triangle
          -- Then, since the angle E is equal to each of the angles HKF, GHM, the angle HKF is also
          -- equal to the angle GHM. [C. N. 1]
    have hPKM_LMM' := CommonNotion1 hang₀ hLMM'
          -- Let the angle KHG be added to each; therefore the angles FKH, KHG are equal to the angles
          -- KHG, GHM.
    have hsum₁ := (CommonNotion2 hPKM_LMM' (rfl : ∠ K C L = _)).trans (add_comm _ _)
          -- But the angles FKH, KHG are equal to two right angles; [I. 29] therefore the angles KHG,
          -- GHM are also equal to two right angles.
    have hKML := CommonNotion1 hsum₁.symm
      (Prop29.interior hPKML.1.swap_left hPKML.rotate.sameSideOf.symm).symm
          -- Thus, with a straight line GH, and at the point H on it, two straight lines KH, HM not
          -- lying on the same side make the adjacent angles equal to two right angles; therefore KH is
          -- in a straight line with HM. [I. 14]
    have hM'K := hM'Q.trans_opposite hQK
    have hKMM' := Prop14 hM'K.symm (by
      rw [angle_symm hLMK.ne₁₂ hLMK.ne₂₃.symm]
      exact hKML)
          -- And, since the straight line HG falls upon the parallels KM, FG, the alternate angles MHG,
          -- HGF are equal to one another. [I. 29]
    obtain ⟨hM'MLP, hM'P, hPL', hdir⟩ := Prop45.whole_geom hPKML hLMM'L' hM'K hKMM'
    have hM'ML_MLP := Prop29.alternate hM'MLP hM'P
          -- Let the angle HGL be added to each; therefore the angles MHG, HGL are equal to the angles
          -- HGF, HGL. [C. N. 2]
    have hsum₂ := CommonNotion2 hM'ML_MLP (rfl : ∠ C L L' = _)
          -- But the angles MHG, HGL are equal to two right angles; [I. 29] therefore the angles HGF,
          -- HGL are also equal to two right angles. [C. N. 1]
    have hMLP := CommonNotion1 hsum₂.symm
      (Prop29.interior hLMM'L'.2.swap_right hLMM'L'.sameSideOf.swap).symm
          -- Therefore FG is in a straight line with GL. [I. 14]
    have hPLL' := Prop14 hPL' hMLP
          -- And, since FK is equal and parallel to HG, [I. 34] and HG to ML also, KF is also equal and
          -- parallel to ML; [C. N. 1; I. 30] and the straight lines KM, FL join them (at their
          -- extremities); therefore KM, FL are also equal and parallel. [I. 33]
    have hlen := CommonNotion1
      ((len_symm K P).trans (Prop34 (A := P) (B := L) (C := K) (D := C) hPKML).2.1)
      ((Prop34 (A := L) (B := L') (C := C) (D := M') hLMM'L').2.1.trans (len_symm L' M')).symm
    have hpar :=
      Prop30 hPKML.1.swap_left hLMM'L'.1.symm.swap_right hdir.triangle.acb
    obtain ⟨-, h33⟩ := Prop33 hpar hlen hdir
          -- Therefore KFLM is a parallelogram.
    have hwhole : Parallelogram K P L' M' := ⟨hpar.swap_right, h33.symm.swap_right⟩
          -- And, since the triangle ABD is equal to the parallelogram FH, and DBC to GM, the whole
          -- rectilineal figure ABCD is equal to the whole parallelogram KFLM.
    rw [List.map_cons, Magnitude.sum, ← add_assoc, ← hadded,
      ← hLMM'L'.quadArea_reverse_rotate,
      ← quadArea_add_of_parallelograms hp₀ hLMM'L'.rotate.reverse hKMM' hPLL']
  -- Therefore the parallelogram KFLM has been constructed equal to the given rectilineal
  -- figure ABCD, in the angle FKM which is equal to the given angle E.
  -- Q. E. F.
    exact ih M' L' hwhole ((angle_onRay_right (OnRay.of_beyond hKMM') hPKML.1.1).trans hang₀)
      (fun u hu => hts u (List.mem_cons_of_mem _ hu))

end Elements.BookI
