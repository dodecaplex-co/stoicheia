# Book I: the brief

*The current decisions for Book I in one place: its words, how its statements say Euclid's
phrases, its representations, its shared steps, the choices its statements make, and its
exceptions. It gathers what the plan, the decisions
and the first mates' reports (`first-mate-02`, `first-mate-03`,
`first-mate-04`) settled, and agrees with the code. A
disagreement found later is recorded and reconciled, as
[FORMALIZATION.md](../FORMALIZATION.md) asks. The reasons are in those reports; this
page keeps the outcomes.*

## The words

Book I's words are the foundations every later book uses, in `Elements/Foundations/`.

| File | What it holds |
|---|---|
| `Words.lean` | The primitive words of the formalization, each `opaque`: `Point`, `Line`, `Circle`, `OnLine`, `SameSide`, `Between`, `OnCircle`, `InsideCircle`, `Centre`; and words defined from them, `Collinear`, `OppositeSides`, `OutsideCircle`, `LinesMeet`, `LineMeetsCircle`, `CirclesMeet`. |
| `Magnitudes.lean` | Lengths, angles and areas: `Magnitude` of each kind, which can be added and compared and nothing more, with `‖A B‖`, `∠ A B C`, `△ A B C` and the right angle `∟`. Each kind has a `0`, a convenience from System E for the "line" from a point to itself. The sum of a list of magnitudes, `Magnitude.sum`, says "any number" (II.1, I.45, II.14). |
| `Definitions.lean` | The definitions that do work: Definition 10 (`IsRightAngle`, with `IsAcute` and `IsObtuse`), Definition 15 (an axiom, `Definition15`: the radii of a circle are equal), the triangles (`Triangle`, `Equilateral`), the square of Definition 22 (`Square`) and parallels (`Parallel`, Definition 23). The isosceles and right-angled triangles of Definitions 20 and 21 have no Lean word: no statement or proof needs one. |
| `Phrases.lean` | Phrases Euclid never defines, as abbreviations: `SameSideOf`, `OppositeSidesOf`, `OnRay`, `InsideTriangle`, `AreParallel`, `Parallelogram` and its area `quadArea`; points in order on a straight line, `InOrder`, with `segments` and `endOf` (II.1); and a rectilineal figure given with its triangles (Definitions I.14 and I.19), as triangles that lie apart, `Apart`, or fitted together, `Fitted` and `Rectilineal`, each with its area as given, with `OnFiniteLine`, `OnOrInsideTriangle`, `Corners` and `triples`. |
| `Postulates.lean` | The five postulates, each an `axiom`. |
| `CommonNotions.lean` | The five Common Notions, each a theorem; Common Notions 3 and 5 rest on tacit laws of magnitudes. |
| `Tacit/` | <!-- count:tacit-rules -->36<!-- /count --> tacit rules taken as axioms, each answering to a rule of System E save one, that every circle has a centre (`exists_centre`, from Definitions I.15 and I.16, by the owner's decision of 18 October 2026), which answers to none ([AXIOMS](../../AXIOMS.md), section 4); nine, marked † there, reflect choices in how we write the geometry: seven concern lengths, angles and areas, one is that centre, and one is our form of superposition; that a circle's radius is not nothing (`radius_ne_zero`, a rule of ours from 25 October to 14 November 2026) is proved from System E's Metric 1: `Diagram.lean`, `Transfer.lean`, `Constructions.lean`, `Metric.lean`, `Magnitudes.lean` and `Superposition.lean`. |

## How the statements say Euclid's phrases

| Euclid | Lean |
|---|---|
| "the straight line AB" | the points `A`, `B`, and, where a straight line is needed, the `Line` through them (Postulate 1) |
| "AB is equal to CD" | `‖A B‖ = ‖C D‖` |
| "the angle ABC" | `∠ A B C` |
| "the triangle ABC is equal to the triangle DEF" | `△ A B C = △ D E F` |
| "on the same side of AB" | `SameSideOf C D A B` |
| "AB is parallel to CD" | `AreParallel A B C D` |
| "the parallelogram ABCD" | `Parallelogram A B C D`, its area `quadArea A B C D` |
| "the square ABDE" | `Square A B D E` |
| "greater", "less" | `<` between magnitudes of one kind |

A problem is an `∃` theorem returning what it constructs; a theorem is an implication.
Hypotheses come from the setting-out, conclusions from "I say that".

## Representations

- **A straight line is whole.** A `Line` is the whole straight line, named by any two of its
  points. I.2 still produces DA and DB by Postulate 2, as Euclid does, before it finds G and L
  on them. I.5 produces AB and AC by Postulate 2 too, as Euclid does, and proves
  the angles under the base at any points of them produced.
  Where a proof must cut off from a straight line produced, `produce_longer`
  first makes it long enough.
- **Magnitudes, not numbers.** Lengths, angles and areas are separate kinds that add and
  compare. No proof uses coordinates or real numbers; I.47 is about areas, with no
  multiplication.
- **Right angles.** Definition 10 is a predicate, and Postulate 4 makes every right angle
  equal to `∟`, so that each use of Postulate 4 shows on the certificate.
- **Superposition** is one assumption,
  [`Tacit.superposition`](../../Elements/Foundations/Tacit/Superposition.lean), used
  directly only in I.4 and I.8, an elimination rule after System E's (section 3.7), tied to
  a given second triangle: where the triangles ABC and DEF have DE equal to AB and FD to CA,
  and either the angle EDF equal to the angle BAC (I.4) or EF equal to BC (I.8), a proof
  that two magnitudes are equal may suppose ABC applied to DEF, A on D and B on E, its third
  corner on F's side of DE, its sides, its angles and its area kept. The guards require ABC
  to be a triangle and F to be off the straight line DE. I.8 applies the rule with the triangles
  named BCA and EFD: B on E, C on F, and the remaining corner on D's side of EF. The rule
  gives no point: that remaining corner is supposed only in its premise, and the conclusion
  is an equality of two magnitudes fixed beforehand. Where the corner falls is what I.4 and I.8 prove: I.4
  by one ray for one angle and one point at one distance on a ray, both proved in Book Zero, each a
  reduction to the impossible that Euclid does not make (a departure its page names), and I.8 by
  I.7, as Euclid does; Common Notion 4 then carries the kept parts
  over. The rule does not lay off a length on a ray, which is I.3's work: the triangle DEF
  is given. Beside the other axioms it is exactly as strong as I.4 and I.8 together:
  `Audit/TiedRule.lean` proves it from their statements (`superposition_of_I4_I8`). Until
  14 November 2026 the rule was a restricted inference in System E's style, a calculus of
  derivations over symbols (brief 0009); on that day it became one
  plain placement, which gave the corner laid down, and on 15 November 2026, by the owner's
  decision of that day, the rule above
  (its decisions entry). I.22 and I.23 construct
  congruent figures by Euclid's constructions, not by the rule, each with a change its record
  names: both routes are `modified`.
- **What the figure shows** is supplied by System E's tacit rules and the facts proved
  from them: an Intersection rule says when straight lines and circles must meet, and an
  Intersections rule lets a proof take a point where they do. Forty-six rules are now theorems
  with their existing names and types; [FORMALIZATION](../FORMALIZATION.md#rules-now-proved)
  gives their derivations and homes.
- **A rectilineal figure** (I.45) is given by its outline (`Outline`, in
  `Elements/Foundations/Figures.lean`): finitely many simple closed lines of sides, apart or
  nested, so that it may have a corner pointing inwards, holes, separate pieces or contacts
  at corners, its region read from the sides by the parity of a ray's crossings. Equal to the
  figure means equal to its area (`Outline.area`), the sum that every division of it into
  triangles that lie apart gives. Book Zero proves that every outline has such a division
  (`division_exists`), and that any two divisions covering the same points have the same sum
  (`Apart.area_eq_of_same_region`): the step Euclid takes for granted, which David Hilbert
  proved, for his measure of area, and whose argument we follow
  ([the gap catalogue](../reports/gaps-book-I.md#i45), brief 0013). The
  general statement is the main theorem, `Prop45`, and the scope is `full`
  ([#116](https://github.com/dodecaplex-co/stoicheia/issues/116)). The older companions take
  the figure with its division into triangles, checked: triangles that lie apart (`Apart`),
  allowing a figure with a hole; triangles fitted together in a suitable order (`Fitted`,
  `Rectilineal`), for a figure with one boundary; or Euclid's and Oliver Byrne's triangles
  from one corner, under two conditions that `Fitted.fan` shows make them fit together, into
  the figure bounded by the closed line through the corners in order
  (`Prop45.fan_boundary`). Equal to the figure there means equal to those triangles
  together, which is its area. The tag `figure-with-dissection` names these older forms, and
  is no longer a limitation. The companion `Prop45.pair` keeps Euclid's two triangles ABD and DBC,
  unchecked: an area-sum theorem, whose checked case is `Prop45.fan` for the corners D, A,
  B, C.

## Shared steps

The rule of [FORMALIZATION.md](../FORMALIZATION.md), section 6, as Book I applies it:

- **Book Zero**, `Elements/Figure/`, proved from the foundations alone: `Basics.lean`
  (it imports the others of this first list), `Lines.lean` (order on a straight line; `produce_longer`),
  `Sides.lean`, `Rays.lean`, `Angles.lean`, `Lengths.lean`, `Triangles.lean`,
  `Circles.lean`, `Parallels.lean`, `Parallelograms.lean`, `Areas.lean`
  (`area_lt_of_cut`, the strict area comparison in I.39 and I.40), `Sums.lean` (the sums
  of lists, and `InOrder.between_end`) and `Rectilineal.lean` (a fitted figure's triangles
  lie apart, `Fitted.inside_pairwise`); and brief 0013's figures given by their outlines,
  `Convex/`, `Cells.lean`, `Content.lean`, `Outlines.lean`, `Arrangements.lean`,
  `Divisions.lean` and `FanBoundary.lean`, with their helpers in the folders of the same
  names, on the words of `Elements/Foundations/Figures.lean`. `Angles.lean` proves one ray
  for one angle (`onRay_of_angle_eq`), the step that puts the corner laid down in I.4 on
  the ray from D through F; `Superposition.lean` proves it again with its three straight
  lines named (`onLine_of_angle_eq_named`), for the audit, and no proposition imports it.
- **Shared steps that cite a proposition:** `Elements/BookI/Helpers.lean`, with
  `Prop5.base` (I.5's angles at the base, its first clause); and
  `Elements/BookI/HelpersParallels.lean`, for those that cite I.28, I.30 or I.31, with
  `Prop30.meet` (a straight line meeting one of two parallels meets the other, after
  Proclus: Heath, vol. 1, pp. 207 and 316), `Prop30.parallel`, `Prop31.parallelogram`,
  `Prop28.interior` and `Prop28.square`. The other files beside the propositions:
  `HelpersTriangles.lean`, I.20's degenerate case, which cites I.20; `HelpersRules.lean`,
  the rules proved after I.7 and I.13 (below); `HelpersSquares.lean`, I.46's corollaries and
  the facts of a square that cite I.46;
  `Squares.lean`, before I.48, a rectangle or a square drawn as the one named by its sides
  (`rect`, `sq`); `HelpersComplements.lean`, Proclus's two cases of I.43; and
  `HelpersFan.lean`, the companions of I.45.
- **Corollaries after their propositions:** `Prop15.porism`, `Prop29.alternate`,
  `Prop29.interior`, `Prop29.exterior`, `Prop31.line`, `Prop34.bisect`, and
  `Prop46.square_eq` with `Prop46.side_eq` (squares on equal straight lines are equal, and
  conversely, as Heath reports Proclus proving under I.46).
- **Companions beside their propositions** (the exceptions, below): I.39's, I.40's, I.43's,
  I.45's, I.47's and I.48's (`Prop48.sq`); and, in `HelpersParallels.lean`,
  `Prop30.unique` ([`Elements/Companions.lean`](../../Elements/Companions.lean) lists every one). I.43's `Prop43.special` stands
  after `Prop43`, in `Prop43.lean`; its `Prop43.apart` and `Prop43.overlap` stand before it, in
  `HelpersComplements.lean`, which `Prop43.lean` imports, since `Prop43` states their cases and
  cites them. I.45's stand in `HelpersFan.lean`, after `Prop45.lean`, with two bridges:
  `Fitted.fan`, before `Prop45.fan`, which cites I.13; and `Prop45.fan_boundary`, which
  joins the checked fan to its outline and cites I.13 through `Fitted.fan`.

19 October 2026: the statement of `Prop47.general` was challenged by an independent reader
who wrote none of it, and approved as written by the coordinator.

## The statements' choices

Each was approved before its voyage, and the reasons are in the first mates' reports.

- **I.1** states the equilateral triangle on AB alone. `Prop1.construction` keeps
  the choice of P's side when P is off AB, which I.9 and I.11 use.
- **I.9** says that its bisector lies within the angle.
- **I.11** states Euclid's problem with no Q. `Prop11.construction` keeps the sided
  construction for later proofs; Prop11.euclid is a deprecated alias of `Prop11`.
- **I.15** keeps its Porism, which Heiberg brackets, as a theorem of its own.
- **I.22** builds its triangle at a given corner.
- **I.23** puts G on the ray from A through B and F on P's side of AB, as Heath's figure has
  them (vol. 1, p. 294).
- **I.38** lets its two triangles share their vertex, as I.42 needs, and **I.37** reads "in
  the same parallels" the same way, so that I.39 and I.41 need no case for it.
- **I.44** carries out Euclid's "let it be placed" itself (`Prop44.place`).
- **I.47** and **I.48** take their three squares as given, each on either side of the side it
  is described on. `Prop47` constructs outward squares for Euclid's proof; the former
  companion Prop47.special is deprecated, its six side hypotheses unused.

## Policies

- **Postulate 5.** No proof before I.29 uses Postulate 5; I.31's proof does not use it
  either. [`Certificate/ReleaseI.lean`](../../Certificate/ReleaseI.lean)
  and `v1 prove` enforce this boundary in this public cut (alongside `check_fidelity.py` in
  the private development repository).
- **Superposition** only in I.4 and I.8.

## Exceptions

The review records in `review/I/` are the authority, proposition by proposition. Stage 2 of
brief 0006 answered I.40 and I.45 with companions. Since 16 November
2026 the main theorems state the general forms. `Prop47` itself makes the transfer from outward
squares to squares on either side explicit. I.40 and I.47 have scope `full`; so does I.45, by its
main theorem, which takes the figure by its outline; it has been full since 22 October 2026, after it
was `restricted` to a supplied checked division from 20 October (#116):

| Proposition | Scope | Main theorem | Companions | Tag |
|---|---|---|---|---|
| I.5 | full | any triangle with AB equal to AC, an equilateral one as well | | `hypothesis-dropped`: Definition I.20 distinguishes isosceles from equilateral triangles, and the statement asks only that AB equal AC |
| I.11 | full | AB and C alone, F off AB and CF at right angles to AB | none; `Prop11.construction` is its own sided helper | |
| I.39 | full | one vertex or two: A and D need not be distinct | `Prop39.special`, which names AD when the vertices are distinct | |
| I.40 | full | equal bases anywhere on one straight line | `Prop40.join`, which names AD when the vertices are distinct; `Prop40.special`, the equal bases end to end, as BC and CE | |
| I.43 | full | three cases: Euclid's figure, the two parallelograms about the diameter meeting at one point K of it; then the two apart and the two overlapping, Proclus's further cases, as Heath gives them (vol. 1, p. 341) | `Prop43.special`, Euclid's figure alone; `Prop43.apart`, the two parallelograms apart; `Prop43.overlap`, the two overlapping | |
| I.45 | full | any figure given by its outline | `Prop45.pair`, Euclid's two triangles, unchecked; `Prop45.apart`, `Prop45.figure` and `Prop45.fan`, for a figure given with a checked division into triangles; `Prop45.append` and `Prop45.sum`, the construction; `Prop45.fan_boundary`, which joins a checked fan to its outline | `figure-with-dissection`, for the older supplied-division companions |
| I.47 | full | squares independently on either side of each base | `Prop47.sq`, the theorem of the squares on the straight lines (`sq`), as Books II and III name them | `rectangle-by-its-sides`, for `Prop47.sq` |
| I.48 | full | the three squares given, each on either side of the side it is described on | `Prop48.sq`, whose hypothesis is an equality of the squares on the straight lines (`sq`) | `rectangle-by-its-sides`, for `Prop48.sq` |

Since 26 November 2026 `Prop43` states Euclid's figure and Proclus's two further cases
together, its proof carrying Euclid's argument for his figure and taking the other two cases
from `Prop43.apart` and `Prop43.overlap` (`review/I/43.toml`). The main
theorems of I.39, I.40, I.43, I.45 and I.47 state the general forms; the companions `Prop39.special`, `Prop40.special`,
`Prop43.special` and `Prop45.pair` keep the text's worked configuration;
Prop47.special is deprecated in `Elements/Deprecated.lean` because `Prop47` does not
use its six outward-side hypotheses
([FORMALIZATION.md](../FORMALIZATION.md), section 2).

Reconciled 19 October 2026: I.39 and I.40 follow the text's closing reductio. The contrary
supposition makes the constructed intersection differ from D; either order on the same
ray contradicts equal areas. I.40's general form, since 16 November 2026 its main theorem
`Prop40`, uses the same argument for equal bases anywhere on one straight line; when the
two vertices coincide, I.31 gives their common parallel.

The [overlap catalogue](../reports/overlaps.md) records the retired shortcuts.
The former construction overlaps for I.2, I.3 and I.23 used the existential
superposition rule and are retired. I.2 and I.3 do not rest on superposition. I.23's points
come from I.22 and its angle equality from I.8; its proof rests on the rule of superposition
through I.8 and I.20, which supplies the triangle inequalities.

19 October 2026: I.7's former overlap with Circle 4 is retired. Circle 4 is now a
corollary after I.7, in `Elements/BookI/HelpersRules.lean`, proved from I.7, Definition I.15
and, until 14 November 2026, the axiom Diagram-segment 2, deleted on that day; since
then Book Zero's `on_circle_of_len_eq` takes its place, and the rule speaks of two circles
that do not have the same points (`¬ SameCircle`). Using it to prove I.7 would be circular. The right-angle rule
`adjacent_eq_of_right` and the converse angle-addition rule `inside_of_angle_add` are
corollaries after I.13, in the same file. The other five retired rules were proved in Book Zero's
`Circles.lean`; two, `centre_unique` and `triple_incidence3`, are proved there still, and
three moved after III.2 on 24 October 2026 (below). By the owner's decision of 19 October 2026 ("Please do both. 79 is rather large with so
many books in front of us."), 31 more rules became
theorems in Book Zero's `RuleBase.lean`, `Incidence.lean`, `AreaRules.lean` and
`CirclePoints.lean`, proved that day. On 24 October 2026 Circle 3 followed, proved after
III.2 in `Elements/BookIII/Prop02.lean`, with Circle 2, Points 9 and Intersection 2 moved
beside it, and on 26 October 2026 Circle 1, proved there too. With our own rule that every
circle has a centre, and System E's Metric 1 taken whole since 14 November 2026, the lock
now holds <!-- count:axioms -->42<!-- /count --> axioms, including <!-- count:tacit-rules -->36<!-- /count --> tacit rules.
