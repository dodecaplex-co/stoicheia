import Elements.Figure.Basics
import Elements.BookIII.Squares

/-!
# Book III, Proposition 5

Euclid's text, in Heath's translation: [`heath/III/05.md`](../../heath/III/05.md).
Below, each of Euclid's sentences is a `--` comment, followed by the Lean that
carries it out.

"Cut" is said at the point C (`CirclesCutAt`): the circles meet at C, they are two circles,
and each crosses the other there. Euclid's second point B is not given and not used, by him
or here. The point F of his figure, a point of ABC within CDG, is taken where the circles
cross.

Heath remarks that III.5 and III.6 "could be combined in one. It makes no difference
whether the circles cut, or meet without cutting, so long as they do not coincide
altogether" (vol. 2, p. 12). So it is here: the conclusion follows already from "two
circles" and the common point C, without the crossing, by the same line from the centre
(`Prop6.combined`, after III.6).
-/

namespace Elements.BookIII

open Tacit

/-- If two circles cut one another, they will not have the same centre. -/
theorem Prop5 {C E : Point} {ABC CDG : Circle} (hcut : CirclesCutAt ABC CDG C) :
    ¬ (Centre E ABC ∧ Centre E CDG) := by
  -- For let the circles ABC, CDG cut one another at the points B, C;
  /- Of the two points, the proof uses C alone. Where the circles cut at C, ABC passes
     within CDG: F is a point of ABC within CDG (`CrossesAt.inside`). -/
  obtain ⟨hC_ABC, hC_CDG, -, hcross, -⟩ := hcut
  obtain ⟨F, hF_ABC, hF_in⟩ := hcross.inside
  -- I say that they will not have the same centre.
  -- For, if possible, let it be E; let EC be joined, and let EFG be drawn through at random.
  rintro ⟨hE_ABC, hE_CDG⟩
  have hCE : C ≠ E := ne_of_centre_of_on hE_ABC hC_ABC
  obtain ⟨EC, -, -⟩ := Postulate1 E C hCE.symm
  /- EC is joined [Post. 1]; the proof then uses only its ends. Euclid draws EFG "at
     random"; ours is chosen: it is drawn through F, and produced beyond F it meets CDG at
     G. One straight line from E meeting the circles at two points is all the argument
     needs, as Heath says under III.6 (vol. 2, p. 13). -/
  have hFE : F ≠ E := ne_of_centre_of_on hE_ABC hF_ABC
  obtain ⟨EFG, hE_EFG, hF_EFG⟩ := Postulate1 E F hFE.symm
  obtain ⟨G, hG_CDG, -, hGFE⟩ := line_circle_beyond hF_in hF_EFG hE_EFG hFE.symm
  -- Then, since the point E is the centre of the circle ABC,
  -- EC is equal to EF. [I. Def. 15]
  have hECF : ‖E C‖ = ‖E F‖ := Definition15 hE_ABC hC_ABC hF_ABC
  -- Again, since the point E is the centre of the circle CDG,
  -- EC is equal to EG.
  have hECG : ‖E C‖ = ‖E G‖ := Definition15 hE_CDG hC_CDG hG_CDG
  -- But EC was proved equal to EF also;
  -- therefore EF is also equal to EG, the less to the greater: which is impossible.
  have hEFG : ‖E F‖ = ‖E G‖ := CommonNotion1 hECF.symm hECG.symm
  /- F lies between E and G, so EF is the less, as in Euclid's figure. -/
  have hlt : ‖E F‖ < ‖E G‖ := len_lt_of_between (between_symm hGFE)
  rw [hEFG] at hlt
  exact lt_irrefl _ hlt
  -- Therefore the point E is not the centre of the circles ABC, CDG.
  -- Therefore etc.
  -- Q. E. D.

end Elements.BookIII
