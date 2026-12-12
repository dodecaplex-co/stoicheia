# Formalization

How a proposition of Euclid becomes a Lean theorem here, what the theorem may claim, how
the Lean follows the argument, where its lemmas live, and what each kind of check shows.
The Lean is plain Lean 4.35, with no Mathlib and no other dependency (put the toolchain the
README's [Run it](../README.md#run-it) installs on your `PATH` first). In this public Book I cut, plain-Lean
[`v1`](../v1/README.md)
runs the shipped release checks; internal development guides (`docs/STYLE.md`, `docs/WORKFLOW.md`,
`AGENTS.md`, `docs/reports/outside-review-01-guide.md`) and private-repository tooling
(`scripts/`, `Staging/`, `model/`, `book/names.md`) live in the development repository
and are not shipped in this cut. Of `tests/`, which lives there too, the cut ships one file, the
audit regression [`tests/r771-audit-test.lean`](../tests/r771-audit-test.lean) (section 7).

## 1. What the code says, and who decides

**The code states what we formalized.** It does not establish that this is what Euclid
intended. When the code, the book's brief, the review record and the page disagree, the
disagreement is recorded (in the review record, or as a brief correction) and every
document it touches is reconciled. It is never settled by quietly editing whichever is
easiest. The early briefs (0001–0003) are kept as history in the development repository.
This cut carries the current [Book I brief](briefs/book-I.md), which agrees with the code;
the later books' briefs are not shipped here.

**No guide grants authority.** This page, STYLE, WORKFLOW and every other guide describe
the standard. None of them grants authority to change the foundations, weaken a check or
publish. Those decisions belong to the repository's owner, working with the coordinator
of the work (`docs/WORKFLOW.md`), and each is recorded in a decision entry of
its own, `docs/decisions/<YYYY-MM-DD>-<slug>.md` (`docs/WORKFLOW.md`, section 10,
"Decision entries"), as those written before entry files are in
`docs/briefs/0002-decisions.md`:

- **The foundations:** everything in `Elements/Foundations/` (the postulates, Definition
  I.15, the tacit rules, the primitive words and magnitudes, the definitions of each book,
  the phrases), and `Certificate/axioms.lock`.
- **Weakening the checks:** weakening, skipping or removing a check, an expected value, a
  lock or a schema, anywhere in the check inputs and protected paths that
  `docs/WORKFLOW.md`, section 10, "Landing work: pull requests", lists (their one
  home). None is ever loosened to let a change through. Adding or strengthening a check is
  ordinary work, done by the owner the orders name, with a regression test where a guard
  defect is fixed (`docs/WORKFLOW.md`, section 8). Either way a change to a
  protected path (`docs/WORKFLOW.md`, section 10, "Protected paths") is named file
  by file in a decisions entry and given a security review before it is merged; a check
  change is a pull request of its own (`docs/WORKFLOW.md`, section 10, "Landing
  work: pull requests").
- **Publishing:** tags, releases and their notes, the GitHub description, and anything
  sent outside the repository. In this public Book I cut, `v1 tag` gates release cuts;
  landing work on main via `scripts/safe_push.py` belongs to the private development repository
  (not shipped in this public cut).

Within an authorized assignment, the coordinator makes the routine decisions delegated to
that role (`docs/WORKFLOW.md`).

## 2. Statements

### Writing one

- The theorem is `Elements.Book<book>.Prop<n>` (`Elements.BookIII.Prop31`), and its
  docstring is Heath's enunciation, exactly; `v1 agree` checks this for Book I in this public cut
  (alongside `check_fidelity.py` in the private development repository).
- A problem is an `∃` theorem returning what it constructs, with the properties that make it
  a solution; a theorem is an implication.
- Hypotheses come from the setting-out, and conclusions from "I say that".
- Points, straight lines and circles take Heath's letters (`BCD` for the circle BCD); a
  straight line he names with one letter becomes two points (`A₁ A₂`); hypotheses are named
  off the letters (`hAB : A ≠ B`, `hA_BCD`).
- Magnitudes are lengths, angles and areas, `‖A B‖`, `∠ A B C`, `△ A B C`, with `∟` the
  right angle and Book II's `rect` and `sq`: they add and compare, and nothing more. "Greater
  than … by" is an equation (the less with the excess is the greater). In a proposition's
  statement and the geometric steps of its proof, no coordinates or real numbers appear,
  and no number measures a length, an angle or an area. Beneath those steps, numbers may
  serve the machinery and say nothing of a figure: a tactic may take a count, as `congr 1`
  does in Book Zero. (Until 14 November 2026 the superposition rule, then a calculus of
  derivations over symbols, numbered its symbols as well; the calculus has left the
  edition.) The zero magnitude is written `0`, in some laws,
  definitions, helpers and proofs: it stands for no magnitude (no length, no angle, no
  area), never for a number Euclid uses. So `‖A B‖ ≠ 0` says that AB is not nothing, and
  `0 < ∠ A C B` that the angle ACB is not nothing. Counts may appear, natural numbers, of
  a figure's corners and of what they make, since a count is part of what "a figure of n
  sides" means: the corners of a closed line of sides, or within a triangle, and a
  corner's place in their list, turned round some number of steps; the sides a ray or a
  finite straight line crosses (`crossingCount`); the closed lines round a point
  (`Outline.depth`); and the tiles and triangles of a division, with the sides they share.
  Counts are added and compared, and two are compared by their remainders on division by
  two, as `Parity.parity_independent` compares two crossing counts. They are part of how
  a figure is defined, not of Euclid's argument
  (decision of 22 October 2026).
- Each book's phrases, and how its statements say them, are in its brief.

### Coverage: does it say what Euclid says?

Read the whole enunciation, setting-out and proof first. Write the proposed statement,
then translate it back into plain words and compare that with the enunciation, before any
proof work. A reviewer who is not the author makes the same comparison, starting from
Heath and the Lean, before reading anyone's account of how they agree. The questions:

- **Quantifiers.** "Any", "every", "any number" survive. A fixed number of named pieces, or
  one pictured placement, needs a stated restriction or a general theorem.
- **Conclusions.** Every conjunction, converse, construction, uniqueness claim and porism
  is accounted for. A conclusion is not dispensable because later propositions do not use
  it.
- **Hypotheses.** Conditions that define the objects Euclid means are told apart from
  restrictions borrowed from the drawing, and every material extra assumption is recorded.
  A hypothesis that only names what his words presuppose (that a triangle's corners are not
  on one straight line) is not a restriction.
- **Cases.** The configurations the statement admits are examined: boundary positions,
  equality, orientation, order, coincidence, greater and less. The proposition decides which
  cases matter, not a generic list of degeneracies.
- **Objects and operations.** What equality, order, area and the rest mean for the
  representation used (section 3).
- **Outputs.** A construction's result is easy to recognise. Where the theorem returns a
  side that determines a square, the page points to what constructs the square.

What these questions catch, from our own history: "any number of segments" stated for
exactly three pieces (II.1); a comparison of straight lines in a circle that excludes
diameters because its perpendicular cannot have length nothing (III.14); a figure taken as a
sum of triangles without saying that they make up the figure (I.45, II.14); a circumference
represented by an angle with no theorem saying what equal measures mean in unequal circles
(III.24, III.26–III.29); an enunciation's clause about angles of another kind left out of
the conclusion (III.16, III.31).

The answer is the record's `[statement]` ([review/SCHEMA.md](../review/SCHEMA.md)), whose
three words are the home of these terms:

- **full:** every clause, for every configuration Euclid's words admit, in the meaning the
  representation gives them. A statement that leaves out one of his hypotheses, and so
  claims more, is still full (III.10's circles need not cut), and is tagged
  `hypothesis-dropped`.
- **restricted:** every clause, but only under extra hypotheses that exclude configurations
  his words admit (as `Prop40.special` is, taken alone, its bases end to end).
- **partial:** some clause has no formal conclusion (as in III.16 and III.31 before their
  mixed-angle companions); the record quotes it
  and gives a clause map.

**A statement, once approved, is frozen:** others write against it. Never change an
approved statement, a porism's or a definition without the coordinator's approval, through
the correction in `docs/WORKFLOW.md`. If it seems wrong or too weak, stop work on
it and say so, with the case that fails; do not work round it. A changed statement or
representation makes the proof, commentary, figure and review claims built on it stale, and
the record's fingerprint shows it.

### Porisms

A porism is a claim too. It is stated after its proposition, as `PropN.porism`, proved
there ("from this it is manifest"), and certified as an entry of its own ("III.1 Por."),
under every policy check. The proposition is not finished until its porism is. A citer cites
the porism by its own name, as Heath's "[III. 1, Por.]" does.

### Companions beside the main theorem

In Book I the main theorem `PropN` states the whole enunciation, and its proof carries Euclid's
sentences. Where his worked configuration is narrower than his words, it may stay as a
companion beside `PropN`, derived from it or proved on its own, where it helps citers:
`Prop39.special`, `Prop40.special` and `Prop45.pair` keep the narrower
statements their main names held until 16 November 2026. The former companion
Prop47.special keeps its statement in `Elements/Deprecated.lean`, deprecated since
5 December 2026: its six side hypotheses were unused by `Prop47`. On 16 November the owner put the general
forms of I.39, I.40, I.45 and I.47 under the main names (a change of statement, not of
name; the general forms' former names stay as deprecated aliases in
`Elements/Deprecated.lean`). `Prop43.special` keeps Euclid's figure for I.43, the
statement `Prop43` held until 26 November 2026; since then `Prop43` states that case and
Proclus's two further cases, which its proof takes from the companions `Prop43.apart` and
`Prop43.overlap` (`review/I/43.toml`). Book II's II.14 still
gives its general form as a companion, `Prop14.outline`. A companion of a third kind ties
a definition to a reading of Euclid's word, where the definition reads the word one way of
several or makes a choice the word does not: III.13's agreements,
`Prop13.touchesInternally_iff`, `Prop13.touchesExternally_iff` and
`Prop13.circlesTouch_iff`, prove for any two circles that touching read at the point of
contact, Heath's reading and ours, holds exactly when the circles are placed as wholes
in the way Euclid draws them; and III.18's `Prop18.contact_locallyEqual` proves that the
angle of contact along a straight line touching a circle is, near the point of contact,
the same angle whichever straight line into the circle names its branch. The fidelity
check reads only `theorem PropN`, so Heath's sentences stay where they are. A companion is
listed in the edition's companions list,
[`Elements/Companions.lean`](../Elements/Companions.lean) (who adds its entry, and when:
WORKFLOW, section 4); it gets a certificate entry ("I.40 join"), which
`Certificate/Facts.lean` checks; it is named in the review record's `companions`; and it
is shown on the page with its own certificate. Each companion is approved as a statement
with `sorry` before anyone proves it.

### Names, and how they change

The library is used as well as read ([README](../README.md#use-it), "Use it"), so its
names are an interface, and they change only in the open.

- **How names are made.** A proposition is `Elements.Book<book>.Prop<n>`, declared in its
  file's module, `Elements.Book<book>.Prop<nn>`; its porism and its companions are
  `PropN.porism` and `PropN.<word>`, in the same file, but for thirteen companions declared
  elsewhere: `Prop30.unique` in `Elements/BookI/HelpersParallels.lean`; `Prop43.apart` and
  `Prop43.overlap` in `Elements/BookI/HelpersComplements.lean`; I.45's seven, `Prop45.append`,
  `Prop45.sum`, `Prop45.apart`, `Prop45.figure`, `Prop45.fan`, `Prop45.fan_boundary` and
  `Prop45.pair`, in `Elements/BookI/HelpersFan.lean`; `Prop47.sq` in
  `Elements/BookI/Squares.lean`; and III.20's `Prop20.circumference` and `Prop20.general` in
  `Elements/BookIII/CentreAngles.lean`. A helper is named for the step it
  supplies (section 6). Other new names follow Lean's own conventions, as the community's
  [naming guide](https://leanprover-community.github.io/contribute/naming.html) sets them
  out: a theorem in `snake_case` (`Prop5.base`, `collinear_of_between`), a predicate or a
  type in `UpperCamelCase` (`OnCircle`, `Parallelogram`), written in `lowerCamelCase`
  where it is part of a theorem's name (`OnRay.of_sameSideOf`, after `SameSideOf`), any
  other definition in `lowerCamelCase` (`quadArea`). A companion is a theorem, so its
  `<word>` follows the same rule: `Prop25.of_circle`, and `Prop24.equalCircles` after the
  predicate `EqualCircles`. `PropN`, `PostulateN`, `Definition15` and `CommonNotionN`
  keep Euclid's numbers.
  A fact about a type is declared in that type's namespace, so dot notation finds it.
  For example, declare `Elements.Arc.measure_eq_iff`, not `Elements.BookIII.Arc.measure_eq_iff`.
  (in this public Book I cut, `book/names.md` is not shipped — see [CERTIFICATE.md](../CERTIFICATE.md)
  and [`book/I/`](../book/I/index.md); `scripts/render.py` generates `book/names.md` from `facts.json`
  in the private development repository).
- **A released name stays, or is deprecated first.** A released name is one that a
  release tag's `Elements` declares (`book-I`, `book-II` and `book-III`, the earlier
  releases' tags, then `stoicheia-book-I`, the tag of this release of Book I, and each after),
  helpers and Book Zero included. It is never renamed or removed without a deprecated
  alias for one release: the old name stays, marked deprecated and pointing to its
  replacement, through the next release, and may go in the release after. Lean then warns
  at every use and names the replacement. Plain Lean has no `alias` command (Batteries
  supplies one), so the alias is written out, dated the day it reaches main:

  ```lean
  @[deprecated NewName (since := "YYYY-MM-DD")]
  theorem OldName : type_of% @NewName := @NewName
  ```

  A definition's alias is an `abbrev` under the same attribute
  (`abbrev OldName := @NewName`), and a declaration
  removed with nothing to replace it stays as it was for that release, marked
  `@[deprecated (since := "YYYY-MM-DD")]`. The one exception is a removal the owner
  approves with no alias. He has named nine, all names of `book-III` that he deleted on
  13 and 14 November 2026. Four are axioms, since an axiom kept under a deprecated name
  would still be assumed: `Tacit.circle_eq`, `Tacit.area_congruent`,
  `Tacit.angle_le_two_right` and `Tacit.angle_eq_zero_of_same_ray` are gone, with no alias
  and nothing that replaces them by name. Five are definitions: the three words for
  touching said of whole circles, `CirclesTouch`, `TouchesInternally` and
  `TouchesExternally`, which each statement that used them now writes out in full, the
  words said at the point (`CirclesTouchAt`, `TouchesInternallyAt`, `TouchesExternallyAt`)
  staying; and `Isosceles` and `RightAngledTriangle`, which no statement or proof used.
  In the private development repository (not shipped in this public cut), `tests/released_names_removed.txt`
  is the list that holds each of the nine, a row a name, with the decision entry that approves
  its removal; `scripts/check_released_names.py` accepts no
  other removal; and the release notes say that the nine are removed and point to the README,
  which names them. A change in the foundations
  is still the owner's decision (section 1). `Staging/` is private to the development repository;
  [`Audit/`](../Audit) is shipped in this cut. Names in either promise nothing.
- **A statement that changes keeps its name.** A proposition's, porism's or companion's
  statement changes only by an approved correction (WORKFLOW, section 2). `PropN` names
  Euclid's proposition whatever its statement, so the name goes with the new statement,
  and where citers need the old one it stays beside it as a companion, as
  brief 0006 keeps III.24's statement before stage 3 as
  `Prop24.equalCircles`. A helper's or a Book Zero fact's statement may change between
  releases; its name follows the rule above.
- **The release notes record the changes:** every name deprecated or removed, listed there
  or in a file they point to, and every statement changed, with where its old form now
  stands or how a proof that used it changes. Book I's notes do not yet hold a full
  comparison with `book-III`'s statements, and say so.

## 3. Representations

**A definition chooses a meaning; it does not prove agreement with Euclid's object.** For a
representation that a proposition or a book depends on, establish what the text needs:

- its domain, and when it is valid;
- that it does not depend on an arbitrary choice;
- that its equality and order say what Euclid's equality and order say;
- a construction or interpretation result connecting it to the object in the figure.

Book II's rectangle is the model. `rect A B C D` is defined by choosing one area of a
rectangle with sides AB and CD (`Classical.epsilon`), and `Rectangle.contained` proves that
every rectangle drawn with those sides has that area, so the choice makes no difference, and
a rectangle in Euclid's figure is the rectangle his words name.

**Bridge theorems sit where the dependency order allows.** A later result cannot justify an
earlier interpretation when the later result already depends on the earlier proposition.
Stage 3's theorems on arcs go after III.29 for this reason, so that the argument cannot run
in a circle.

**A deliberate limit is stated** in the book's brief, carried as a tag of
[review/terms.toml](../review/terms.toml) in each affected record, and shown on each
affected page. A new tag is added there, with its meaning, before any record uses it. A full
formal model of every axiom is valuable further assurance, and a milestone of its own, now
complete: in the private development repository (not shipped in this public cut), Lean checks in `model/` that the ordinary plane satisfies
every locked law (`tests/model/MODEL.md`). It is not a
prerequisite for each new representation, and it does not show that a representation
captures the object in the text.

The representations Books I–III rest on:

| Euclid | Ours | Bridge, or limit | Tag |
|---|---|---|---|
| a straight line | a whole straight line, `Line`, named by any two points (Postulate 1) | Postulate 2 produces a finite straight line beyond an end (`produce`); `produce_longer` makes it long enough to cut from | |
| lengths, angles, areas | `Magnitude` of one kind each, added and compared only | Common Notions proved as theorems | |
| a right angle | Definition I.10 as a predicate, and Postulate 4 making every right angle `∟` | | |
| superposition | `Tacit.superposition`, an elimination rule for a given second triangle, used directly only in I.4 and I.8: where the triangles ABC and DEF have DE equal to AB and FD to CA, and either the angle EDF equal to the angle BAC or EF equal to BC, a proof that two magnitudes are equal may suppose ABC applied to DEF, A on D and B on E, its third corner on F's side of DE; the triangle so laid down keeps its sides, its angles and its area. I.8 applies the rule with the triangles named BCA and EFD: B on E, C on F, and the remaining corner on D's side of EF | the rule gives no point: the remaining corner is supposed only in its premise; where it falls is what I.4 and I.8 prove, I.4 by two reductions to the impossible where Euclid gives only a "because" (a departure its page names) and I.8 by I.7, as Euclid does, and Common Notion 4 then carries the kept parts over. It does not lay off a length: the triangle DEF is given. That the triangle laid down keeps its area is assumed with the rule, not proved; I.4's equal triangles rest on it, and the certificate names it on I.4 and on every entry that rests on I.4 ([the rule](../Elements/Foundations/Tacit/Superposition.lean), [Book I's reading](briefs/book-I.md#representations)). Until 14 November 2026 the rule was a restricted inference in System E's style, a calculus of derivations over symbols (brief 0009); on that day it became one plain placement, which gave the corner laid down, and on 15 November 2026, by the owner's decision of that day, the rule above | |
| the rectangle contained, the square on | `rect`, `sq`, areas defined from lengths | `exists_rect`, `Rectangle.contained`, `Rectangle.eq_rect`, `Square.described` | `rectangle-by-its-sides` (I.47, I.48), `side-not-square` (II.14) |
| a rectilineal figure | given by its outline, `Outline`: finitely many simple closed lines of sides, apart or nested, so that a figure may have holes, separate pieces or contacts at corners; its region read from the sides by the parity of a ray's crossings (`Outline.Region`); and equal to the figure meaning equal to its area, `Outline.area`, the sum of every division of it into triangles that lie apart. The older forms take the figure with its division, checked: triangles that lie apart (`Apart`), triangles fitted together (`Fitted`, `Rectilineal`), or Euclid's from one corner (`Fitted.fan`); equal to the figure means equal to those triangles together | in Book Zero, `division_exists` divides every outline, the content theorem, `Apart.area_eq_of_same_region`, after David Hilbert's theory of content, gives every division of it the same sum (`area_eq`, `area_congr`, `area_of_same_boundary`), and `apart_has_outline` gives every `Apart` an outline with exactly its region; and beside I.45, `Prop45.fan_boundary` gives the checked fan its outline, the closed line through its corners in order | `figure-with-dissection`, for the older forms |
| a circle's centre | `exists_centre` assumes one for every circle, as Euclid's Definitions I.15 and I.16 presuppose, and nothing proves it; named centres remain where other hypotheses or conclusions use them geometrically | III.1 finds it by Euclid's construction; proofs obtain other centres from the geometric data, by that construction where Heath's "[III. 1]" stands (`Prop1.of_circle`), or from the rule where Euclid takes a centre with no reference (decision of 26 October 2026) | |
| a circumference | twice the angle standing on it, `circumference`, `standing`, and for an arc `Arc.measure`; no radius; equal circumferences in III.26 and III.28 are equal in measure and congruent, `Arc.Congruent`; in III.27 and III.29 they are congruent, and in their companions `Prop27.of_measure` and `Prop29.of_measure` equal in measure | proved facts in `Circumferences.lean`; III.20's companion `Prop20.circumference` proves that every circumference is its angle at the centre (`angleAtCentre`, the next row), whatever its size; `Arc.measure_eq_iff` and `Arc.congruent_iff`, in `Arcs.lean` after III.29, say what equal measures and congruence come to | `angle-measure`, `redundant-hypothesis` |
| the angle at the centre standing on a circumference | `angleAtCentre α B K C`: for the centre E and a diameter AEF with A and F on opposite sides of BC, F on K's side, the angles BEF and FEC together, as in III.20's first figure; it may be two right angles or more, a reading made after Heath's notes on III.20 and III.21 (vol. 2, pp. 47–49), not Euclid's, whose angles are less than two right angles. III.20 and III.21 do not use it: III.20 is stated of Euclid's angle BEC, with the centre on A's side of BC, and this angle is that of its companions `Prop20.general` and `Prop20.circumference`, in `CentreAngles.lean` after III.21, and of III.26 and III.27, which cite the first | `angleAtCentre.diameter`: every such diameter gives the same angle; `angleAtCentre.congr`: it is the same for every point that names K's side of BC; `angleAtCentre.within`: it is the rectilineal angle BEC when E is on the other side of BC from K; `angleAtCentre.semicircle`: two right angles when E is on BC; `angleAtCentre.reflex`: with the angle BEC it makes four right angles when E is on K's side; `angleAtCentre.reflex_gt`: it is then greater than two right angles; `angleAtCentre.size`: less than two right angles, two right angles or greater, as E lies; and `Prop20.circumference`: the measure `circumference α B K C` is this angle, for every circumference | `angle-at-centre` |
| a segment | its circle, the ends of its base and a point naming its side, `Arc`, with its points, `InSegment`, and its circumference's, `OnArc`; equal segments read through Common Notion 4 as segments that coincide, `Arc.Congruent` | `placement`, from I.4 and I.8, lays one on another in III.24; only III.24 and `Arcs.lean` may cite it | `segment-with-circle` |
| an angle of a straight line and a circumference | `MixedAngle`, the region it opens near its vertex, compared there with a rectilineal angle | the companions of III.16 and III.31 prove the comparisons; III.18's carry the angle of contact, with its comparisons, to every straight line touching a circle, and `Prop18.contact_locallyEqual` shows that near the point of contact it does not depend on the straight line into the circle that names its branch; no addition, ratio or motion of mixed angles is claimed | `mixed-angles-local` |
| circles cutting | at a point, `CirclesCutAt`: the circles meet there, are two circles (`¬ SameCircle`), and each, however near the point, has points within the other and points outside it (`CrossesAt`). Euclid does not define "cut"; this is our reading | III.5 is stated in it. That circles which cut at a point meet at a second, each passing within the other, the figure Euclid draws, is proved after III.10 (`CirclesCutAt.whole`), and the converse at each common point of such circles after III.13 (`Prop13.circlesCut_iff`) | `touching-at-the-point` |
| the same circle; "two circles" | `SameCircle α β`: every point is on α exactly when it is on β. "Circle" is here the circumference, as in Heath's footnote to III.10 (vol. 2, p. 23), and circles that are the same in this sense are those that, in his words, "coincide altogether" (vol. 2, p. 12). Two circles are different when some point is on one and not on the other (`different_iff`). No statement or definition of the edition uses Lean's equality of `Circle`, and no rule says when two names of the type `Circle` are one: circles with the same points may be two objects in Lean, and everything said of a circle is carried from one to the other by proof | Euclid defines no such term. III.10, III.23 and III.25's companion `Prop25.complete` conclude it. Circles with the same points have the same centre and the same points within (`SameCircle.centre`, `SameCircle.inside`, in `Elements/BookIII/CircleIdentity.lean`, by III.9), and III.24 carries both so. That circles with one centre and a common point are the same is Heath's, from his note on III.5 (vol. 2, p. 12; `Prop6.coincide`, with `Prop6.combined`), proved after III.6 by Euclid's argument for III.5 and III.6, not assumed; III.10 ends by it, `Prop13.no_inside_cases` and `CirclesCut.cut_point` take it to tell two centres apart, and Circle 4 (`Tacit.not_same_side_of_circles_meet`), which comes after I.7, takes the same step from Definition I.15 and Book Zero's `on_circle_of_len_eq` | |
| circles touching | at a point, as Heath prefers to read Definition III.3 (vol. 2, p. 3), `CirclesTouchAt`: the circles meet there, are two circles, and do not cut one another there; contact within, `TouchesInternallyAt`: near the point no point of the inner circle is outside the outer; contact without, `TouchesExternallyAt`: near the point no point is within both. Nothing is said of the rest of the circles | III.6, III.11, III.12 and III.13 are stated in these words. What Euclid's figures show of the whole circles, which have no words of their own, is proved: before III.11 and III.12, by three common points and III.10, that the inner circle is nowhere outside the outer and that of circles touching without neither passes within the other (`Touching.internal_within`, `Touching.external_apart`, in `Elements/BookIII/Touching.lean`); after III.13, that circles which touch have no other common point (`Prop13.common`) and that the reading at the point and the whole-circle figures say the same (`Prop13.touchesInternally_iff`, `Prop13.touchesExternally_iff`, `Prop13.circlesTouch_iff`) | `touching-at-the-point` |

The details, and the reasons, are in the book briefs.

## 4. Constructions: what is given, and what shows it works

For a construction, say:

- what the problem gives;
- which operations the construction uses;
- which objects it returns;
- which properties show that it solves the problem.

The existence of a background object is not circular. III.1 meaningfully shows that the
point it constructs is the centre of a given circle; `exists_centre` supplies the
background existence within the proof. That existence is assumed: III.1 uses it, and so
does not prove it.

Where a problem recovers an object from partial information, keep apart the construction
core, which receives only the data the problem gives, and the correctness argument, which may
use more: evidence that those data satisfy the problem's conditions. Hiding the whole target
inside a structure does not keep them apart. III.25 is the pilot (stage 4): its core receives
the segment only as a predicate on points, with the meeting fact Euclid reads off it, and a
separate theorem shows that the circle it finds is the one the segment came from.

A finite dissection supplied as input is a legitimate convention when it is stated and
checked geometrically. It differs from a theorem that constructs a dissection from any list
of vertices. The edition proves synthetic existence and correctness; an executable language
of constructions is a separate project.

## 5. The Lean as an argument

### Where the words go

- **Heath's words are `--` comments, word for word.** Read in order, the full-line `--`
  comments inside `theorem PropN`'s proof are Heath's proof exactly (indentation aside), and
  the docstring is his enunciation; `v1 agree` enforces this for Book I in this public cut
  (alongside `check_fidelity.py` in the private development repository). A porism's
  sentence is a `--` line in its proposition's proof.
- **The Lean for each sentence sits directly under it.** What a sentence with no Lean
  under it needs, and where a `/- … -/` remark may stand among sentences, is in
  [review/SCHEMA.md](../review/SCHEMA.md#two-stages), "Two stages".
- **Our words are `/- … -/` remarks and docstrings**, in the voice STYLE asks for.

### Correspondence, not resemblance

For every substantive passage, a reviewer should be able to find the formal assertion or
construction, its premises, and the diagram fact or lemma it needed.

- Closely related clauses may share one block of Lean. The setting-out, transitions,
  repeated conclusions and "similarly" need no artificial tactics. A clause proved as a
  porism or a helper points to that declaration.
- **No dummy citations.** Never add a theorem call to make the Lean's dependencies match
  Heath's references. A call that obtains what Euclid's step obtains, by Euclid's means,
  is not a dummy citation, even when the proof then uses less than the call returns
  (decision of 26 October 2026). The Lean
  cites what its argument uses; a difference from Heath's references is shown on the page
  (the generated line, a passage note), and explained in the mishnah only when it is this
  proposition's story.
- **No artificial hypothesis uses.** Never mention a hypothesis only to silence an
  unused-variable warning.
- **Unused hypotheses and surprising dependencies are review prompts, not verdicts.** An
  unused hypothesis may mean the route is not Euclid's, or that our representation makes it
  redundant (circumferences that coincide lie in equal circles already, so III.27 and
  III.29 need no equal circles as stated, and nor does III.27's companion
  `Prop27.of_measure`, for the measure carries no radius). Say so in the handback;
  the record tags it `redundant-hypothesis` where that is the truth. A hypothesis of
  Euclid's that goes unused in his own argument as well as ours stays as he states it,
  with no tag, for the tag marks a redundancy our representation makes
  (decisions, 22 October 2026). In
  III.8, Euclid's proof and ours compare DE with DF on the concave circumference without
  using that F, the more remote, is on it, and DK with DL on the convex circumference
  without using that L, the more remote, is on it.
- A checked intermediate fact tied to a real sentence of Euclid is legitimate, even if the
  final proof term could do without it.
- **The sweep lists the candidates (private repository, not shipped in this public cut).** `python3 scripts/sweep_citations.py` lists every
  binding in a proof that Lean's unused-variables linter, its tactic analysis on, finds
  unused; every `obtain` whose whole result goes unused, as
  `obtain ⟨KF, -, -⟩ := Postulate1 …`, which the linter cannot see; every `have`, `let`
  or `obtain` whose name begins with `_` (`have _ := h…`); and every helper that is a
  proof's whole conclusion (below).
  Each hit is fixed, or, where a sentence of Euclid's stands over the step, declared in
  the record: the passage whose `at` begins a sentence of that run of `--` lines lists
  the binding, by the name the proof gives it, in its `unused`, as `unused = ["hAB_FC"]`
  for I.16's equal bases, or `this` for an anonymous `have`; and
  `check_fidelity.py` (in the private repository) fails a name there that the Lean beneath does not bind
  ([review/SCHEMA.md](../review/SCHEMA.md);
  decisions, 21 October 2026). Nothing else
  declares a hit, and a helper hit is fixed, never declared. The release waits until each
  hit is fixed or declared.
- Cite further earlier results when the argument needs them, and say what each does.
- Prefer local proofs whose facts and cases follow the argument. Automation (`ac_rfl` to
  close a sum of magnitudes, and the like) is fine for a local step it checks.

### Euclid's route, and departures from it

Where the page promises Euclid's argument, the Lean follows it: the propositions he uses, in
his order, and nothing later. Some propositions can be reached by a shortcut he did not take
(III.27, III.30 and III.26's measures by the circumference measure alone: III.27's companion
`Prop27.of_measure` at once, and III.27 itself once III.24's companion `Prop24.equalMeasure`
has made its coinciding circumferences equal in measure);
take his route, for his inferences are the proposition's content.

Where the Lean must part from him, keep his sentences, put Lean under them that does the same
work, and label the change where it happens: a `/- … -/` remark in the Lean, and a passage in
the review record. A step argued another way is a `different` passage, and makes the route
`modified` or `alternative`; other passages mark a lemma for a step he takes for granted
(`helper`), sentences carried by one step (`grouped`), a case his figure leaves aside
(`case`), a step the statement already gives (`given`) or a passage with no Lean
(`unformalized`). Helpers and facts he reads off his figure without writing them, groupings,
steps already given and cases taken in his own argument or beyond his statement leave his
route `euclid`, when no citation or construction changes. A case within his statement that
his proof does not reach and the Lean proves by an argument not his (`case`, as A = B in
I.2), another construction, a citation departure or a sentence of his proof reached by a
proposition he does not cite there or an argument not his makes the route `modified`
([review/SCHEMA.md](../review/SCHEMA.md)). A substantial alternative proof
is displayed as an alternative, with Euclid's text kept in full and no suggestion that
unrelated Lean carries its sentences (III.24's proof by the radii, from stage 3 on). Where
an axiom already contains the proposition, or supplies a step of its proof (as
`exists_centre` does in III.1, and superposition's kept area in I.4), the proof
reconstructs Euclid's reasoning within our foundations and does not establish the rule:
the record's `[overlap]` and the overlap catalogue (`docs/reports/overlaps.md`) say so.
Changes to the parser or renderer that such a layout needs are shared infrastructure, and
never a licence to bypass the fidelity check.

### Helpers

A helper supplies one identified step: what Euclid reads off the figure, a case he leaves to
the reader, a fact he takes for granted. Its docstring says which. It never hides the whole
conclusion behind a name: if `Prop7.short` proved I.7, the page would show nothing of
Euclid's argument. I.7 is the example to follow: its helpers settle where D can fall and what
the figure shows, and the main proof keeps every step of Euclid's reductio. The sweep above
reads each proof term and lists a proposition, porism or companion whose proof comes down,
in every case, to one helper that none of its own steps feeds, or that cites a helper
stating exactly what it states.

A construction core kept apart under section 4 carries Euclid's sentences of construction,
not a step he takes for granted; where the proposition calls it, the record shows it as a
`grouped` passage naming it, and the proposition keeps the correctness argument under his
sentences. III.1 takes its three steps under his sentences, by I.10,
`Prop1.perpendicular_chord` and I.10; `Prop1.construction` gathers them in one theorem,
which `Audit/Centre.lean` pins.

## 6. Where lemmas live

Search the library before writing a helper, and cite what is there rather than keep a copy. A
helper another page has proved is imported and cited with a pointer ("as in III.1",
`Prop1.perpendicular`), never proved again.

- **A helper for one proposition** goes before it in the same file, named
  `PropN.something`, with a docstring saying what Euclid takes for granted.
- **A porism, or any corollary,** goes after its proposition (`Prop15.porism`). A
  consequence of one proposition that later proofs share is a corollary after it
  (`Prop29.alternate`, `Prop31.line`, `Prop34.bisect`).
- **Book Zero,** `Elements/Figure/`, holds facts every figure needs, proved from the
  foundations alone. It imports no proposition, ever.
- **A shared step that cites a proposition** lives at or after that proposition in the
  dependency order: in `Elements/BookI/Helpers.lean`, named after it (`Prop5.base`); in
  `Elements/BookI/HelpersParallels.lean` if it cites I.28, I.30 or I.31 (`Prop30.meet`,
  `Prop31.parallelogram`); in `Elements/BookII/Rectangles.lean` for Book II's steps that
  cite Book I; in `Elements/BookIII/Squares.lean` for Book III's that cite Books I or II; and
  in `Elements/BookIII/Circumferences.lean` for those that cite III.20–III.22; in
  `Elements/BookIII/Feet.lean`, after III.2, for `foot_between`, whose last step is Circle
  1, proved after III.2 since 26 October 2026
  (the entry that moved the step,
  the retirement). A new shared module (stage 2's
  `Elements/Figure/Sums.lean`, stage 3's placement and arcs, brief 0013's figures given by
  their outlines, in `Elements/Figure/` and `Elements/Foundations/Figures.lean`) has an
  owner, and its place in the order is set in the brief.
- **Imports.** Import `Elements.Figure.Basics`, the book's ground, every proposition cited,
  and the module of every shared step cited (`Elements.BookI.Helpers`,
  `Elements.BookI.HelpersParallels`). A proof cites an earlier book as `BookI.PropN`,
  `BookII.PropN`, and does not open it: in a Book III file a bare `Prop4` means III.4.
- **Staging (private repository, not shipped in this public cut),** `Staging/`, holds the statements that a stage of brief 0005, or of a later
  brief, adds or changes, each with `sorry` where its proof is due, until it moves to
  `Elements/`, and only the proofs allowed there during development.
  Its files import the modules of `Elements` they need. `lake build Staging` builds every
  file under `Staging/`, whether or not the root `Staging.lean` imports it, so a staged
  file need not be added to the root; nothing outside `Staging/` imports them, so nothing
  staged reaches a proof or the certificate. `Staging/.gitkeep` keeps the directory, which
  the build reads, when nothing is staged. A changed main theorem is staged as
  `Elements.Book<B>.Staging.PropN`, since the `PropN` it replaces is still declared in
  `Elements`; it takes the name `Elements.Book<B>.PropN` when it moves.

Moving a theorem or an axiom behind a helper does not remove its logical contribution: the
certificate walks through helpers and shared steps, and the review reads transitive
dependencies.

## 7. The foundations, and the policies the checks enforce

<!-- claim:postulate2-derivable:earlier-set -->
On 13 November 2026, Postulate 2 was proved in Lean from the other 47 axioms of the
edition's earlier set of 48. Euclid's postulates stay axioms even where derivable;
that is the edition's rule. The line and circle rules used in that derivation have
since changed, and the current set is the 42 axioms of `Certificate/axioms.lock`.
The earlier derivation has not been checked against this set, and no current lemma
in `Audit/` proves Postulate 2 without using it, so no claim of derivability from the
current set is made.

- **Every assumption is an `axiom` in `Elements/Foundations/`:** the five postulates,
  Definition I.15 and <!-- count:tacit-rules -->36<!-- /count --> tacit rules, <!-- count:axioms -->42<!-- /count --> in all, each tacit rule from System E (or
  LeanEuclid's corrections of it) with its citation, save one that answers to none of its rules
  (AXIOMS.md, section 4; its section 1 marks nine choices in how we write the geometry): every circle has
  a centre (`exists_centre`), added by the owner's decision of 18 October 2026, which
  Euclid's Definitions I.15 and I.16 presuppose (brief 0008,
  section 2), and which stays an assumption that nothing in the edition proves. A second
  rule of ours, that a circle's radius is not nothing (`radius_ne_zero`), added by the
  owner's decision of 25 October 2026 (its decisions entry)
  since Euclid draws every circle with a distance (Postulate 3), gave way by the owner's
  decision of 14 November 2026 (Metric 1 whole)
  to System E's Metric 1 taken whole, `len_eq_zero_iff`: a length is nothing exactly when
  its two ends are one point. The radius rule, and `len_self`, Metric 1's first half, are
  proved from it (section 7, "Rules now proved"). One assumption is carried inside a
  rule: superposition's triangle laid down keeps its area, as it keeps its sides and
  angles, and the certificate names it wherever a proof rests on it. Four rules left the
  lock by the owner's decisions of 13 and 14 November 2026
  (the unused rules,
  the kept area,
  the same circle), each deleted, and none
  kept as a theorem in System E's form:
  two that no proof used (the upper bound in System E's Metric 5, that no angle is greater
  than two right angles, and the forward half of its Diagram-angle 1), Metric 9, whose work
  the kept area now does in I.4, and Diagram-segment 2, that
  circles with one centre and equal radii are one circle, in whose place "the same
  circle" is defined (section 3) and Euclid's III.5 and III.6 do their own work.
  [AXIOMS.md](../AXIOMS.md#4-our-set-beside-system-e), section 4, "What System E assumes
  and we do not take", says of each of the four what is proved here and what is assumed. A new
  rule, or a change to one, is a foundation decision (section 1);
  `Certificate/axioms.lock` holds every axiom's exact statement, with every definition that
  the axioms' statements or the propositions', porisms' and companions' statements reach
  (`Touches`, `rect`, `Parallel`), so that no word can change what an axiom or a claim
  says, and `v1 prove` enforces [`Certificate/axioms.lock`](../Certificate/axioms.lock)
  (all <!-- count:axioms -->42<!-- /count --> axioms and locked `[vocabulary]` definitions) in this public cut. In the private
  development repository (not shipped in this cut), it changes only through
  `check_fidelity.py --write-lock`, together with a decisions entry, and with the model
  brought to it in the same change, as `tests/model/MODEL.md`, "Changing the axioms",
  says. No CI job holds the model to the lock: the one workflow, `verify`, runs none of
  the model's checks (section 9). At a release, `v1 chain` asks for the formal model's
  check: its control E22 is red unless the record of that check, given as evidence, is
  green and names the digest of the cut's manifest, and the model's pin of the lock, given
  with it, holds this lock's digest. Review an axiom's statement and strength, not
  only the count. An assignment to finish a proof is never permission to add an axiom that
  asserts its conclusion.
- **Nothing gets round the kernel:** no `native_decide`, `decide +native`,
  or any other command of the kinds below, in any Lean file the edition builds under
  [`Elements/`](../Elements) and [`Audit/`](../Audit) (and, in the private development repository,
  `Staging/` and `model/`, which are not shipped in this public cut). Only in the private
  repository's `model/Check.lean` and `model/Check/`, `run_cmd` may be the first word on its
  line followed by `Check.Generator.<ident>` or `(Check.Generator.<ident>`, since those
  files run the generator. Every other forbidden command or attribute is still refused
  there, and an `axiom` is refused everywhere under `model/`. In the private repository,
  `check_fidelity.py` matches each as a whole word, and `#eval`, `#exit`, `#guard_panic`, `#time`, `#with_exporting`
  and `#guard` also closed up to the word after them, since Lean reads the longest
  command it knows (`#evalx` is `#eval x`), in
  the Lean with its comments and the text of its string and character literals taken
  out, read as Lean reads them, raw strings and escapes among them (`native_decide` even
  in a comment or a string). The code in an interpolated string's `{…}` holes is read
  too; a string whose braces Lean could read either as text or as holes of code, one not
  just after `s!`, `m!`, `f!` or `throwError` whose two readings end in different places,
  is refused, since the scan cannot tell which Lean will do. So is a character literal
  or a raw string closed up to a name or a token that holds a character outside ASCII
  (`a℃'}'`, Mathlib's `⁻¹'`, `a℃r"\" …"`): Lean may read on through the `'` or the `r`
  as part of that name or token, and then a `"` or `}` the scan took for a literal's
  text opens a string or closes a hole, hiding the code after it; an `s!`, `m!`, `f!`
  or `throwError` so closed up (`a℃s!"{"`) is not taken to begin an interpolated string,
  so the string after it is refused if its braces could be holes (#234):
  - `native_decide`, `bv_decide` and `bv_check`, and `decide` with its `native` option,
    have the compiler vouch for a proof in the kernel's place; since `decide +native`,
    `decide (native := …)` and a whole configuration given by `(config := …)` all set
    that option, the word `native`, wherever it stands, and `(config := …)`, spelled
    `config` or `«config»`, are refused;
  - `set_option debug.…`, and its escaped spelling `set_option «debug».…`, which Lean
    reads the same way, with or without a space before the guillemet
    (`set_option«debug».skipKernelTC`): `debug.skipKernelTC` skips the kernel, and
    `debug.byAsSorry` and its kin put `sorry` in place of a proof;
  - `set_option doc.…`, and its escaped spelling `set_option «doc».…`, with or without
    that space (`set_option«doc».verso`): with `doc.verso`
    or `doc.verso.module` on, Lean reads a docstring as Verso and runs the Lean in its
    code blocks, an `#eval` among it, while the file is built, though the scan takes
    docstrings out with the comments; refusing the options keeps every docstring inert;
  - `#eval`, `run_cmd`, `run_elab`, `run_meta`, `run_tac`, `by_elab`, `initialize` and
    `builtin_initialize` run a program when the file is built or imported, which could
    declare an axiom without the word, or write any file, a check or `facts.json` among
    them;
  - `elab`, `elab_rules`, `macro` and `macro_rules` give syntax a meaning written in
    code, which could hide any of the others behind a new name. The simproc commands,
    `simproc`, `dsimproc`, `simproc_decl`, `dsimproc_decl` and `simproc_pattern%`, with
    their `builtin_`, `sym_` and `cbv_` forms, give `simp` code that runs the next time
    it is used in the file, and `set_library_suggestions` does the same for the tactics
    that suggest lemmas. An attribute can register code that Lean runs while a file is
    built or printed. The scan refuses the attributes whose names it lists: any whose
    name ends in `elab` (`command_elab`, `term_elab`, `doElem_elab`, `inductive_elab`,
    and so `delab` and `app_delab`), `macro` (`builtin_macro`), `tactic` (`tactic`,
    `grind_tactic`, `try_tactic`), `init`, `proc` (`simproc`, `dsimproc`, `sym_simproc`,
    `sevalproc`), `discharger`, `unexpander` (`app_unexpander`), `precheck`
    (`quot_precheck`), `formatter`, `parenthesizer`, `control_info`, `code_action`,
    `rpc_method`, `linter`, `parser` (`term_parser`, `command_parser`, `tactic_parser`),
    `pass` (`cpass`), `suggestion` or `suggestions` (`try_suggestion`,
    `library_suggestions`), `check` (`deferred_doc_check`, `package_code_quality_check`),
    `handler` (`missing_docs_handler`), `provider` (`code_action_provider`), `fn`
    (`unused_variables_ignore_fn`), `module` (`widget_module`), `hooks`
    (`run_parser_attribute_hooks`) or `Attr` (`simprocAttr`, `cbvSimprocAttr` and the
    other names Lean gives its simproc attributes); `builtin_doc`; and any whose name
    begins with `doc_` or `builtin_doc_` (`doc_role`, `doc_directive`, `doc_code_block`,
    `doc_command` and the rest). A reading of Lean 4.35's attributes found these to
    register code that Lean, its editor or Lake runs. A list of names trails the
    attributes each Lean release adds, so the scan also refuses every attribute that is
    not one of the five the edition uses, `deprecated`, `expose`, `inherit_doc`,
    `irreducible` and `simp` (`ATTRIBUTES_ALLOWED`; `scripts/negative/attribute_allowlist.py`
    plants `csimp` and `instance`, which no name above catches): an attribute a later Lean
    adds is refused until it is added to that list, in a change of its own;
  - `implemented_by`, `extern` and `unsafe` put code in place of a definition;
  - `#guard_msgs` with `drop`, in any of its forms (`(drop all)`, `(drop error)`,
    `(drop warning)`, `(drop info)`, `(warning, drop all)` and the rest, with or without
    spaces), takes the messages it matches out of the build: with `drop all` or
    `drop error` a theorem that Lean refused still builds, resting on `sorryAx`, and
    with `drop warning` the warning that a declaration uses `sorry` is gone. It is
    refused in every file the scan reads, the audit lemmas and the model among them, with
    no exception, since no file needs it
    (decisions, 21 October 2026); a need for
    one is asked for in a change of its own;
  - `#guard_msgs` with `substring`, in any setting (`(substring := true)`, or `false`),
    with or without spaces, beside any filter or option: with `substring := true` the
    docstring need only appear somewhere in the messages, so a docstring that is only
    part of the messages (`error`), an empty one, or none, matches an error and takes it
    out of the build. It is refused in every file the scan reads, with no exception,
    since no file uses it;
  - `#guard_msgs` under a docstring that pins an error, one that holds `error:`, the
    word Lean writes before each error it checks: the docstring matches
    the error, and the error leaves the build as with `drop`. It is refused in every
    file the scan reads but two, which pin errors on purpose:
    `model/Check/RoundTrip.lean` pins the generator's refusals, each over a `run_cmd`,
    and `model/Model/Audit.lean` pins one refusal of `#check`. Neither wraps a
    declaration, and review reads any new pin there. The scan reads both files, so the
    allow-list names what it would otherwise refuse
    (decisions, 21 October 2026). A
    `#guard_msgs` whose docstring pins only info messages or warnings, as the audit
    lemmas' pins do, or that has none, is not refused;
  - `#guard_panic`, which takes every message of the command it wraps out of the build
    once any one holds the word `PANIC`, an error among them;
  - `#time` and `#with_exporting`, each of which wraps the command after it: Lean reads
    the longest token it knows, so `#timeaxiom planted : False` is `#time` and an axiom,
    which a reader of `#` and one name would miss. No file uses either, so both are
    refused wherever they stand, closed up to a command or not (#234);
  - `#guard`, which evaluates its test by compiling and running it while the file is
    built, as `#eval` does. Lean has no token `#guard_x`, so it reads `#guard_x` as
    `#guard _x`, and the scan refuses `#guard` before anything but the rest of Lean's
    other `#guard` tokens, `#guard_msgs` and `#guard_expr`, which run nothing and are not
    refused (`#guard_panic` has its own item). No file uses `#guard`; the coordinator
    decided its refusal on 22 October 2026, as a tightening (#234);
  - a token declared in the file and ending in a character a name may hold, or one
    Python's `\w` takes, a letter, a digit, `_`, `'`, `!`, `?` or `℃` among them, once
    trimmed of blanks as Lean trims it: after
    `infixl:65 " +x " => Nat.add`, Lean reads `2 +x1set_option` as `2`, `+x`, `1` and
    `set_option`, so `2 +x1set_option«debug».byAsSorry true in theorem …` builds on
    `sorryAx`, while the scan, which does not read a file's tokens, takes `x1set_option`
    for one name; and the same holds of `" +x' "`, `" +x! "` and `" +x? "`. The
    coordinator decided the refusal on 22 October 2026 for a token ending in a word
    character, and widened it the same day to the rest of a name's characters, as
    tightenings (#234). A token is each string literal of
    `notation`, `infix`, `infixl`, `infixr`, `prefix`, `postfix`, `syntax`, `macro`,
    `elab`, `binder_predicate`, `declare_simp_like_tactic` or Mathlib's `notation3`, read
    as Lean reads it, escapes, gaps and raw strings among them, on any line of the
    command: from the command's word to its first `=>` outside brackets, or, for a
    `syntax` or `declare_simp_like_tactic`, which has none and may hold a literal after
    a spaced precedence (`syntax "a" term :max " +x " : term`), to the next command,
    known by a word of Lean's own that begins one, by `@[` or by a `#` before a letter.
    Every literal there is read, a `&"…"`, which declares no token, among them, and a
    string in the next command too when that command begins with a word of a library,
    as Mathlib's `lemma`. It is refused in every file the scan reads, with no exception,
    since none declares one (the decision entry
    gives the count);
  - `#exit` stops Lean reading the file, though a reader and the checks here read on.
- **Superposition** only in I.4 and I.8.
- **Placement,** Euclid's application of one figure to another, only in III.24 and the
  bridge theorems of `Elements/BookIII/Arcs.lean` (brief 0006): outside its own files,
  `Elements/BookIII/Placement.lean` and `Elements/BookIII/Placement/`, no other Lean under
  `Elements/` names `placement` or a lemma of the `Placement` namespace, and no entry but
  III.24 calls on one.
- **Postulate 5.** No proof before I.29 uses Postulate 5; I.31's proof does not use it
  either. Books II and III come after Book I and may use it throughout.
- **Circle 2 and Circle 3.** Neither `Tacit.inside_of_between` nor
  `Tacit.outside_of_between` is an axiom: since 24 October 2026 both are theorems, proved
  after III.2 in `Elements/BookIII/Prop02.lean`. No entry before III.2 may use either,
  whether through its own proof or through a lemma it uses, and an entry after III.2 that
  uses one cites III.2. The check holds this whatever the lock. No entry may rest on either
  rule as an axiom; and each name must be in the axiom lock, or name a theorem whose
  `proved_rules` entry in `facts.json` includes another forbidden circle rule still in the
  lock as an axiom, or whose `proved_rule_cites` entry includes III.2, with III.2 proved
  and resting on neither rule. Thus a proved rule remains forbidden through the axiom
  beneath it, or, if it is proved from III.2, as both now are, every entry that uses it
  cites III.2 through it, so that no entry before III.2 can use it (no later citations,
  below); a missing name, a proof with neither, or a proof citing an III.2 that is
  missing, unproved or itself resting on either rule, fails the check.
- **No later citations:** no proof cites a proposition that does not come before it.
- **Complete books stay complete:** every proposition of a complete book is proved, with
  both figures and a mishnah, and so is every porism and companion attached to it.
- **Primitive words stay `opaque`,** so Lean knows of them only what the axioms say.

In this public Book I cut, plain-Lean [`v1 prove`](../v1/README.md) stages a clean copy of
the tree, builds every shipped Lake library (`Elements` and `Audit`), evaluates
[`Certificate/ReleaseI.lean`](../Certificate/ReleaseI.lean) (checking Book I's frozen
statements, Postulate 5 boundary before I.29 and on I.31, superposition restricted to I.4
and I.8, citation order, and zero `sorryAx`), checks [`Certificate/Facts.lean`](../Certificate/Facts.lean)
against [`Certificate/axioms.lock`](../Certificate/axioms.lock) (every locked axiom's exact
statement and every locked `[vocabulary]` definition), walks every non-toolchain module in the
built environment to reject any `sorryAx` (unused declarations, instances, and `warn.sorry false`
included) or unlocked axiom regardless of namespace, and replays `Elements` with
`leanchecker --fresh Elements`. Alongside it, `v1 agree` stages and rebuilds current sources,
checks Heath's enunciation and `--` proof comments against Lean-resolved
`Elements.BookI.Prop<n>` declarations, resolves Lean citations across Book I pages and comments,
checks relative links/anchors across all Markdown files in the cut outside `v1/`, and
enforces recursive single-owner Book I coverage in `units/units.json`.

### Private-repository checks not shipped in this public cut

The public Book I cut ships none of `scripts/`, `Staging/`, or `model/`. Of `tests/` it ships
one file, the audit regression [`tests/r771-audit-test.lean`](../tests/r771-audit-test.lean),
which [the page of axioms](../AXIOMS.md#the-tacit-rules-36) cites for the three rules that take
a point clear of a finite list: under one interpretation, in which there is a single point, it
has Lean's kernel check that the other 39 axioms hold and that those three fail, though their
plain forms hold. It is a test, not a file the edition builds, so the rule above against
commands that run a program does not reach it: it uses `run_cmd` to write out each interpreted
statement, and adds each as a theorem, which the kernel checks. `v1`'s control B-91 compiles it
as a module of the cut; the build of `Elements` or of `Audit` does not. To run it, from the root
of the cut, give
`lake build Audit` and then `lake env lean tests/r771-audit-test.lean`: it passes when the
second command exits 0, and it then prints
`r771-audit-test: PASS (39 remaining axioms; three singleton counterexamples; no avoid-list dependencies)`.
In the
private development repository, `scripts/check_fidelity.py`, `scripts/negative_tests.py`,
`scripts/check_kernel.py` (running `nanoda` on exports), and `scripts/check_model_kernel.py`
run additional source scans and replays over `Elements/`, `Staging/`, `Audit/`, and `model/`
(including the Mathlib-backed Euclidean model `Model` and `Check` packages, `model/.lake`
exclusion rules, and `model/Check/` `run_cmd` generator allowlists). Historical Python
lexical-scanner edge cases tracked against `scripts/check_fidelity.py` (#320 on `#`-prefixed
tokens, #317 on quote/comment-like tokens such as `]'`, `×'`, `⊕'`, `//`, `\/` and declared
operator tokens) apply to that private Python source scanner rather than to this public cut's
compiled-environment Lean checks in `v1 prove`. [`Certificate/Facts.lean`](../Certificate/Facts.lean)
remains the build-time certificate generator under `Certificate/`.

### Rules now proved

19 October 2026: eight rules became theorems, taking the lock from 87 axioms to 79.
Each keeps its `Elements.Tacit` name and exact type. The namespace preserves the
interface; it does not make a declaration an assumption. The certificate follows each
proof to the assumptions it uses.

| Theorem under `Elements.Tacit` | System E label | Derivation and home |
|---|---|---|
| `adjacent_eq_of_right` | Diagram-angle 3, one half (Postulate 4 is the other) | I.13 makes adjacent angles two right angles; Common Notion 3 removes the given right angle. Proved after I.13, in [`HelpersRules.lean`](../Elements/BookI/HelpersRules.lean). |
| `not_same_side_of_circles_meet` | Circle 4 | Of two circles that are not the same circle (`¬ SameCircle`). Their centres are two points, for about one centre circles with a common point have the same points, by Definition I.15 and Book Zero's `on_circle_of_len_eq`; and I.7 excludes two common points on the same side. Proved after I.7, in [`HelpersRules.lean`](../Elements/BookI/HelpersRules.lean). |
| `centre_unique` | Generalities 2 | The straight line through two supposed centres A and B, produced beyond B to P and beyond A to Q on the circle (Intersections 5), would make BP less than AP, which is AQ (Definition I.15), and AQ less than BQ, which is BP. Proved from the foundations in [`Circles.lean`](../Elements/Figure/Circles.lean); until 26 October 2026 two supposed centres bisected the same straight line through the circle, by Circle 1 and Definition I.15. |
| `inside_of_between` | Circle 2 | III.2's corollary `Prop2.within`, III.2 for points on or within the circle. Proved after III.2 in [`Prop02.lean`](../Elements/BookIII/Prop02.lean) since 24 October 2026; from 19 October it was proved from Circle 3 in `Circles.lean`. |
| `exists_point_outside_circle` | Points 9 | A point between two points on the circle is within it, by III.2; Postulate 2 produces the line beyond the circumference, avoiding the given finite list, and III.2, by `Prop2.within`, puts the new point outside. Proved after III.2 in `Prop02.lean` since 24 October 2026, when Circle 3 joined it there; it was proved in `Circles.lean`, from Circle 3, before. |
| `line_meets_circle_of_opposite_sides` | Intersection 2 | Intersection 1, betweenness and Pasch 2 locate a crossing between the given points (Book Zero's `between_at_crossing`); III.2, by `Prop2.within`, puts it inside, and Intersections 5 gives two distinct points of the circle on the line. Proved after III.2 in `Prop02.lean` since 24 October 2026, when Circle 3 joined it there; it was proved in `Circles.lean`, from Circle 3, before. |
| `triple_incidence3` | Triple incidence 3 | Angle addition and positivity, Intersection 1, and the order and side rules locate a crossing and carry its side relation to the given point. Proved in `Circles.lean`. |
| `inside_of_angle_add` | Diagram-angle 2, converse | I.13, angle addition, positivity and the side rules exclude each way the point could lie outside the angle. Proved after I.13, in `HelpersRules.lean`; the forward rule, `angle_add_of_inside`, stays an axiom. |

The proofs of Points 9 (`exists_point_outside_circle`) and Intersection 2
(`line_meets_circle_of_opposite_sides`) used Circle 3; since 24 October 2026 they take
that step from III.2 itself (`Prop2`, `Prop2.within`). The certificate's walk passes
through proved rules, so no proposition, porism or companion before III.2 may use either
of them, as with Circle 2 and Circle 3 themselves (section 7).

By the owner's decision of 19 October 2026 ("Please do both. 79 is rather large with so
many books in front of us"), 31 more rules became theorems, proved that day. They were
proved against a lock of 79 axioms, which they took to 48; in the meantime our own rule
that every circle has a centre (`exists_centre`, section 7) had joined the lock, so the
lock that holds them both went from 80 axioms to 49. Euclid's six stay assumptions, and
no certificate entry rests on Circle 2 or Circle 3.
The 31 are proved in four Book Zero modules that `Elements/Figure/Basics.lean` imports, so
every proposition reaches them as before. They use earlier retired rules as proved
theorems, and their theorem dependencies are acyclic. No replacement's axiom closure
contains a retired axiom, Circle 2 or Circle 3, and none cites a proposition.

| Theorem under `Elements.Tacit` | System E label | Derivation and home |
|---|---|---|
| `centre_inside` | Generalities 3 | A centre that were not inside would lie on a straight line through an inside point beyond it, and its radii to the two crossings would be unequal. Proved in [`RuleBase.lean`](../Elements/Figure/RuleBase.lean). |
| `on_circle_of_len_eq` | Diagram-segment 3, the half that Definition 15 doesn't give | The centre itself is excluded, since a radius is never nothing. A point within would be nearer the centre than the place where the straight line from the centre through it, produced, meets the circle (Intersections 5); a point without would be farther than the place where that line leaves the circle (Intersections 4). Proved in `RuleBase.lean`, since 26 October 2026 without Diagram-segment 2, which gave the step before. |
| `same_side_symm` | Same side 2 | Two circles about points of the line cut on A's side, by Intersection 5, Generalities 3 and Intersections 8; Same side 4 then makes B's relation to A follow from A's to B. Proved in `RuleBase.lean`. |
| `exists_point_same_side` | Points 5 | Postulate 2 extends a line from a point of L beyond B; Pasch 2 puts its endpoint on B's side. Proved in `RuleBase.lean`. |
| `ne_of_between` | Between 1 | Coincidence would make the forbidden reversed order identical to the given order. Proved in `RuleBase.lean`. |
| `on_line_of_between_ends` | Between 3 | If the middle point were off the line, Pasch 2 would put the last endpoint off it too. Proved in `RuleBase.lean`. |
| `pasch4` | Pasch 4 | The other two collinear orders put the endpoints on the same side by Pasch 2. Proved in `RuleBase.lean`. |
| `same_side_refl` | Same side 1 | Choose a point on its side and apply transitivity to that relation twice. Proved in `RuleBase.lean`. |
| `triple_incidence1` | Triple incidence 1 | Two angle decompositions would make each of two angles greater than the other. Proved in `RuleBase.lean`. |
| `pasch3` | Pasch 3 | Join A and C to another point of the line: Pasch 2 puts B within the angle they make there, and Triple incidence 1 then forbids A and C one side. Proved in `RuleBase.lean`. |
| `inside_not_on` | Generalities 4 | The point is not the centre, by the radius rule, proved from Metric 1; the straight line from the centre through it, produced beyond it, meets the circle (Intersections 5), and the radius there would be the radius to the point and something more. Proved in `RuleBase.lean`, from the centre that `exists_centre` gives; until 26 October 2026 Circle 1 put the point between itself and a crossing. |
| `eq_of_len_eq_zero` | Metric 1 | Read off Metric 1 taken whole (`len_eq_zero_iff`), since 14 November 2026. Proved in `RuleBase.lean`; from 26 October to 14 November 2026 a circle drawn about one end through the other (Postulate 3) had the straight line for a radius, and the radius rule made it something; before that it was proved from Generalities 3 and 4 and Diagram-segment 3's half, and so rested on Circle 1 and Diagram-segment 2. |
| `inside_of_len_lt` | Diagram-segment 4 | A point outside would lie beyond a circumference crossing, whose radius is shorter than its distance. Proved in [`Incidence.lean`](../Elements/Figure/Incidence.lean). |
| `len_lt_of_inside` | Diagram-segment 4 | Produce the line from the centre through the interior point to the circumference; its distance is a part of the radius. Proved in `Incidence.lean`. |
| `ne_of_between_ends` | Between 1 | Coincident endpoints would make a sum containing a positive length equal to zero. Proved in `Incidence.lean`. |
| `on_line_of_between` | Between 2 | Join the endpoints and use incidence of the middle point and uniqueness of their line. Proved in `Incidence.lean`. |
| `between_of_between_left` | Between 4 | Length addition and strict comparison exclude the other two orders of A, D and C. Proved in `Incidence.lean`. |
| `between_of_between_right` | Between 5 | Collinear orders, length comparison and one extension exclude both contrary arrangements. Proved in `Incidence.lean`. |
| `circles_meet_of_on_inside_outside` | Intersection 4, in LeanEuclid's corrected form | Take the first circle's centre (`exists_centre`), and `circlesMeet_of_centre`, which takes it as a hypothesis, does the rest: on the second circle, the centre is the witness; within it or outside it, a crossing of the second circle lies between that centre and a point on or within the first circle, and so within the first by Diagram-segment 4, giving the two witnesses for Intersection 5. Proved in `Incidence.lean`. I.22, the rule's one user before 26 October 2026, has the centre and now reaches `circlesMeet_of_centre` instead, through `CirclesMeet.of_triangle_ineq`, so it rests on neither `exists_centre` nor Circle 1. Until 26 October 2026 the crossing was taken from any point within the first circle and put within it by Circle 1. |
| `exists_point_opposite_side` | Points 6 | Produce the line from B through a point of L; Pasch 3 separates its endpoints. Proved in `Incidence.lean`. |
| `circles_meet_opposite_side` | Intersections 9 | Choose a point opposite B and take the common circle point on that point's side. Proved in `Incidence.lean`. |
| `exists_point_between` | Points 3 | A smaller concentric circle supplies one interior division; repeat within a smaller segment to avoid each forbidden point. Proved in `Incidence.lean`. |
| `line_meets_circle_of_inside` | Intersection 3 | Produce the line in both directions from the interior point to obtain distinct circumference points. Proved in `Incidence.lean`. |
| `not_between_of_between_between` | Between 7 | The three orders obtained from circle crossings each contradict length addition. Proved in `Incidence.lean`. |
| `same_side_or` | Same side 5 | Were A, B and C on three sides, the line would cross all three sides of the triangle ABC, or, when the three are in a straight line, cross it at one point between each pair; neither can be. Proved in `Incidence.lean`. |
| `triple_incidence2` | Triple incidence 2 | Extend BA through A. The two-side rule locates the extension, and Triple incidence 1 excludes the contrary arrangement. Proved in `Incidence.lean`. |
| `pasch1` | Pasch 1 | Opposite sides would give a crossing before B, contradicting Pasch 3 on the full segment. Proved in `Incidence.lean`. |
| `exists_point_on_line_off_line` | Points 2, with "distinct from M" | Choose a point of L; if it is on M, a second point of L differs from it and cannot also be on M. Proved in `Incidence.lean`. |
| `area_swap` | Metric 8 | Successive cuts prove reversal for a triangle; collinear and repeated corners have zero area. Proved in [`AreaRules.lean`](../Elements/Figure/AreaRules.lean). |
| `between_of_area_add` | Diagram-area 2, converse | In either contrary collinear order, area addition would make each of two areas greater than the other. Proved in `AreaRules.lean`. |
| `exists_point_on_circle` | Points 7 | Intersect a line through an interior point that avoids every other forbidden point. Proved in [`CirclePoints.lean`](../Elements/Figure/CirclePoints.lean). |

24 October 2026: Circle 3 became a theorem, taking the lock from 49 axioms to 48 (#294;
the decision entry). It keeps its name and
exact type, and is proved after III.2 in `Prop02.lean`, where Circle 2, Points 9 and
Intersection 2 (above) moved with it, each keeping its name and type.

| Theorem under `Elements.Tacit` | System E label | Derivation and home |
|---|---|---|
| `outside_of_between` | Circle 3 | Were the point beyond within the circle or on it, III.2's corollary `Prop2.within` would put the point between within it. Proved after III.2 in [`Prop02.lean`](../Elements/BookIII/Prop02.lean). |

A client that previously imported only the foundations must now import the theorem's
home. Book Zero still imports no proposition. I.7 cannot be established independently
through Circle 4, since that theorem now uses I.7; nor III.2 through Circle 2 or Circle 3,
since both now use III.2, as the [catalogue](reports/overlaps.md) explains.

No certificate entry uses Circle 2 or Circle 3. I.12 finds the crossing X of
CD with AB between the centre C and the point D on the circle, proves X inside
by `InsideCircle.of_between_centre`, and uses Intersection 3
(`line_meets_circle_of_inside`, proved since the second retirement) to find two points of
the circle on AB. The proved
Intersection 2 has no user in the published proofs.

26 October 2026: Circle 1 became a theorem, taking the lock from 49 axioms to 48 (#477;
the decision entry). It keeps its name and
exact type, and is proved after III.2 in `Prop02.lean`, beside Circle 2 and Circle 3. Book
Zero, III.1, its porism and III.2 had stopped using it that day: where the point within is
the centre, Book Zero's `between_of_centre_chord` gives the step from Definition I.15,
Between 6 and our radius rule, without it.

| Theorem under `Elements.Tacit` | System E label | Derivation and home |
|---|---|---|
| `between_of_inside_chord` | Circle 1 | The point within is neither point of the circle (Generalities 4), so of the three points one is between the other two (Between 6); were either point of the circle between the others, III.2's corollary `Prop2.within` would put it within the circle. Proved after III.2 in [`Prop02.lean`](../Elements/BookIII/Prop02.lean). |

From III.7 on, 19 entries use it through their own proofs and the proved rules beneath
them, and each cites III.2; an entry before III.2 that used it would cite III.2 too, which
the check on later citations refuses.

14 November 2026: two rules became theorems, and one rule took their place, taking the lock
from 44 axioms to 43 (the decision entry).
System E's Metric 1 is assumed whole, `len_eq_zero_iff`: a length is nothing exactly when its
two ends are one point. Each of the two keeps its name and exact type.

| Theorem under `Elements.Tacit` | System E label | Derivation and home |
|---|---|---|
| `len_self` | Metric 1, its first half | Read off Metric 1 taken whole. Proved in [`Metric.lean`](../Elements/Foundations/Tacit/Metric.lean). |
| `radius_ne_zero` | none: a rule of our own until 14 November 2026 | Were the centre on its own circle, the circle would be that one point: a point within it (Points 8), joined to the centre and produced (Intersections 5), would meet the circle there, and so lie between the centre and itself, and by Metric 1 the two lengths would be nothing. Proved in `RuleBase.lean`. |

14 November 2026, the same day: two more rules became theorems, and one rule took their
place, taking the lock from 43 axioms to 42. Three points on one straight line make no
triangle, `area_eq_zero_of_collinear`: System E's Metric 6 and the first half of its
Diagram-area 1, said once. Each of the two keeps its name and exact type; the Book Zero lemma
that said the same, `Elements.area_eq_zero_of_collinear`, stays as a deprecated name for the
rule (`Elements/Deprecated.lean`).

| Theorem under `Elements.Tacit` | System E label | Derivation and home |
|---|---|---|
| `area_degenerate` | Metric 6 | A triangle with a repeated corner has its corners on one straight line: through A and B (Postulate 1), or, when B is A, through A and a point taken apart from it (Points 1). Proved in [`RuleBase.lean`](../Elements/Figure/RuleBase.lean). |
| `area_eq_zero_of_on_line` | Diagram-area 1, its first half | Read off the one rule; its guard that the first two corners differ is no longer used. Proved in [`Transfer.lean`](../Elements/Foundations/Tacit/Transfer.lean). |

14 November 2026, the same day: Intersections 5 became a theorem, and a weaker rule took its
place, one for one. A straight line that goes on beyond a point within a circle passes out
of the circle (`line_leaves_circle`): the rule gives no point beyond B unless one is given,
which is Postulate 2's work, and not the crossing, which is Intersections 4's.

| Theorem under `Elements.Tacit` | System E label | Derivation and home |
|---|---|---|
| `line_circle_beyond` | Intersections 5 | Postulate 2 produces the straight line from C through B beyond B; `line_leaves_circle` gives a point D of it beyond B not within the circle; D is on the circle, or Intersections 4 gives the crossing between B and D; and lengths, with the three orders of three points on a line, put B between that crossing and C. Proved in [`Transfer.lean`](../Elements/Foundations/Tacit/Transfer.lean), before Book Zero, since Book Zero's order lemmas rest on it. |

## 8. Completion claims

A completion label and its certificate cover the same declarations: the main theorem, its
porism, and every companion the page shows. A certificate entry is `proved`, `sketched` (a
`sorry` in its own proof, through its helpers and shared steps) or `proved-pending` (resting
on a `sorry` only through what it cites). A proof that compiles against unfinished
dependencies is provisional, and is presented as finished only when its dependency closure
is. The summaries of what is complete (the README's rows, CERTIFICATE.md, the index pages) are
generated from `facts.json` and the review records, never written by hand.

## 9. What the checks show

Each kind of evidence below establishes something definite, and leaves something to review.
A claim on a page or in the README says which kind of evidence it rests on. `v1 scan`,
`v1 reads`, `v1 score` and `v1 tag` read files this public Book I cut does not hold, and none
of them can pass on this cut alone; [the README](../README.md#release-checks-that-need-the-development-repository)
says what they need. `v1` has more subcommands than the table names; see [its README](../v1/README.md).

| Evidence | What it establishes | What it leaves to review |
|---|---|---|
| Lean accepts the theorem (`lake build`, `lake build Audit`) | The formal derivation in `Elements/` or `Audit/` is accepted by the kernel, under its dependencies. | Whether the statement and its hypotheses express the intended claim. |
| Release proof, lock, environment audit and kernel replay (`v1 prove`) | Clean-staged builds of `Elements` and `Audit`, `Certificate/ReleaseI.lean` policies, `Certificate/axioms.lock` (including `[vocabulary]`), zero `sorryAx` and zero unlocked axioms across every non-toolchain module of the built environment, and `leanchecker --fresh Elements` kernel replay all pass. | Independence from a fault in Lean's kernel or logic (`leanchecker` runs Lean's kernel); runtime behaviour of arbitrary elaborators during build; mathematical meaning. |
| No `sorryAx` in anything in the built environment | No admitted proof hole remains in any built project module, including unused declarations and instances. | Whether an assumption or a definition already contains the result (an overlap). |
| Text, fidelity, name, link and unit agreement (`v1 agree`) | Always stages and rebuilds current sources, verifies Heath's enunciation and `--` proof lines against Lean-resolved `Elements.BookI.Prop<n>` declarations, resolves cited Lean names, checks links/anchors across all Markdown files in the cut outside `v1/`, and verifies recursive Book I unit ownership in `units/units.json`. | Whether the Lean beneath Heath's sentences carries their meaning; `[review]` stamp freshness (`v1 chain`, control E10). |
| Overlap audit (`lake build Audit`) | Compiled audit lemmas (`Audit.I_4_steps`, `Audit.I_8_angle`, `Audit.superposition_of_I4_I8`, `Audit/Centre.lean`, near misses, retained derivations) compile with their Lean-reported axiom lists pinned. | That no other unexamined overlap exists ([the overlap catalogue](reports/overlaps.md)). |
| Public cut and leak scan (`v1 cut`, `v1 scan`) | Copies `v1/book-I-include.txt` into a manifest-hashed cut (refusing `.py`/`.sh`, reserved `MANIFEST.tsv`, symlinks/non-regular entries) and scans for plain-text credentials, emails, home paths, private hosts, keyfiles and private names. | Obfuscated, split or encoded secrets, or semantic program behaviour. |
| Unit reads, score and release gate (`v1 reads`, `v1 score`, `v1 tag`) | Verifies unit gate records and strict 3-way owner settlements against unit dependency read sets, enforces strict multi-family scoring (exact quarters, standing-item shared-gap exemption), and makes the release decision: `v1 tag` runs the release chain, then the release gate on the chain's report, with the owner's word bound to the tree it reads, and adds nothing of its own. | Human/reviewer judgment in unit reviews, whole-book readings, and owner settlements. |

The private development repository (not shipped in this public cut) also holds `nanoda`
kernel-export checks (`scripts/check_kernel.py`), Python fidelity/citation-sweep and negative
tests, numerical and hyperbolic model checks (`tests/model/`), and the Mathlib-backed formal
Euclidean model (`model/`). Its one CI workflow, `verify`, runs none of them: it reads Git
objects alone and requires the recorded `v1` result of the content a pull request brings.

The certificate describes proof-term dependencies, and nothing more. "This proof uses
Postulate 5" is a fact about our proof. By itself it establishes neither the consistency of
the foundations, nor the necessity of an axiom, nor the independence of the parallel
postulate, nor that the Lean means what Euclid meant. A claim that a result cannot be
proved without the postulate names its evidence and its kind. The evidence is an
interpretation in which the other axioms hold and the result's own statement fails, its
hypotheses met; that the postulate fails there is not enough, and a result whose statement
stays true there needs a different analysis. The kind is numerical until a proof replaces
it, and even then the pages keep "this proof uses".

### Construction rules

A construction rule is an axiom whose conclusion asserts that something exists. Set aside
the axiom's leading "for all" binders and the hypotheses of its implications, and unfold
this project's definitions in what remains: `CirclesMeet`, `LineMeetsCircle`, `LinesMeet`,
`Collinear`, and an instance that gives an order its meaning. The axiom is a construction
rule when an `∃` then stands in positive position. `And` and `Or` keep a position's sign;
`Not` and the left of an implication reverse it; either side of an `Iff` counts at both.
Only an `∃` written out, or one those definitions give, is counted: an existence stated
another way, as `¬ ∀ x, ¬ P x` or by an axiom that is not a proposition, would not be, and
no axiom in the lock states one so. Any other structure or inductive type is read as a
word and never unfolded: what its fields or constructors say is not read. So Postulates 1,
2, 3 and 5, the rules that give a point (`exists_point` and its kin) and the rules that
conclude that two circles, a straight line and a circle, or two straight lines meet are
construction rules. A rule that concludes `Triangle`, which denies that three points lie
on one straight line, is not; nor is one that assumes an existence only in a hypothesis.
`Tacit.superposition` is not one: it names the corner laid down only in a premise, and
concludes an equality of two magnitudes. (On 14 November 2026, as one plain placement, it
gave that corner and was one; before that it concluded the structure `Superposition.Rule`,
a word, and was not.)

The certificate computes the list from Lean's statements of the axioms
(`construction_rules`; [FIELDS](../Certificate/FIELDS.md)). Like the rest of the
certificate, it is a fact about our proofs' dependencies. Until 14 November 2026 it also
gave, for each law that I.4's and I.8's derivations cited inside the placement, the
construction rules beneath that law's proof (`cited_laws`; brief 0009, question 4).
