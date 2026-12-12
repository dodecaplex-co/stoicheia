# Overlaps: where a rule already says what Euclid proves

Our foundations take some rules as axioms. A rule overlaps a proposition when it already
says what Euclid proves there, or carries a step of his proof. A proof that rests on such a
rule does not establish the proposition independently of the rule: it shows that Euclid's
reasoning goes through within our foundations.

This page is the catalogue as it stands on the foundations of 15 November 2026. It has four
rows. Everything dated, the earlier tables, the rows that have closed and how the first
rows were found, is kept apart in the catalogue's history, as it
was written; that history is not shipped in this public cut ("How the rows were found", below).

## The kinds of overlap

- **States it**: the rule, read for the proposition's figure, is its statement, or says
  more.
- **Gives it at once**: the proposition follows from the rule in a short proof, from at
  most three rules, that cites no proposition.
- **Supplies a step**: inside a proof, the rule carries a step that is the proposition's
  own content, or a case of it.
- **Equivalent**: over the other axioms, the rule and the named propositions together
  each imply the other.

"First enters" names the first proposition, in Euclid's order, whose proof rests on the
rule, or, where a row takes one of superposition's two cases, on that case of the rule
(the rule itself first enters in I.4). Each proposition's page lists every rule its proof
rests on, under "What it rests on", and `facts.json` holds the same lists
([Certificate/FIELDS.md](../../Certificate/FIELDS.md)).

## Current overlaps

| Proposition | Assumption | Kind | First enters | Audit lemma |
|---|---|---|---|---|
| [I.4](#i4) | Superposition (`superposition`), keeping sides, angles and area | Supplies steps: the rule places A on D and B on E with the third corner on F's side of DE, keeping the base BC, the angles and the area of ABC, so once I.4 shows the third corner falls on F, each of I.4's four equalities follows | I.4 | [`Audit.I_4_steps`](../../Audit/Overlaps.lean) |
| [I.8](#i8) | Superposition (`superposition`), keeping the angles | Supplies a step: the rule places B on E and C on F with the third corner on D's side of EF, keeping the apex angle BAC, so once I.8 shows the third corner is D, the angle BAC is equal to the angle EDF | I.8 | [`Audit.I_8_angle`](../../Audit/Overlaps.lean) |
| [I.4 and I.8](#i4-and-i8) together | Superposition (`superposition`), the whole rule | Equivalent over the other axioms: with them the rule proves I.4 and I.8, each through its own proof that the corner laid down is the given corner (the rows above), and the two propositions together prove the rule. It gives neither proposition at once: it carries steps of each | I.4 | [`Audit.superposition_of_I4_I8`](../../Audit/TiedRule.lean); [`Audit/Superposition.lean`](../../Audit/Superposition.lean) pins the converse dependencies |
| [III.1](#iii1) | `exists_centre`, our rule: every circle has a centre | Supplies a step, in two places: inside the construction, a centre for the proof that the middle point D is within the circle; and, in the reductio, the supposed centre G | III.1 | None; [`Audit/Centre.lean`](../../Audit/Centre.lean) pins the type and the axioms of III.1's construction |

The whole-rule row records equivalence with two propositions together; the rule does
not state either proposition verbatim. No assumption in the lock has been found to give
a proposition at once in the short-proof sense above.
[How the rows were found](#how-the-rows-were-found) says what was looked at; it is
a search, not a proof that there is no other overlap.

### I.4

Euclid applies the triangle ABC to the triangle DEF, shows that B falls on E and C on F,
and concludes: "Thus the whole triangle ABC will coincide with the whole triangle DEF, and
will be equal to it" (Heath, vol. 1, p. 248). The figure that coincides with DEF is the
triangle after it has been moved, and Euclid still calls it "the whole triangle ABC".

Our rule of superposition lays ABC down hypothetically with A placed on D, B placed on E, and its third corner F' on F's side of DE (`SameSide F' F L`), keeping its sides, its angles and its area. The first corner coincidence (`B` with `E`) is already part of the placement premise `‖D E‖ = ‖A B‖`. I.4 then shows that the rays and third corner coincide (`F'` is `F`), so that the triangle laid down is DEF, and each of its four equalities comes from what the rule keeps: the kept base makes BC equal to EF, the kept area ABC equal to DEF, and the kept angles the angles at B and C equal to those at E and F (`Elements/BookI/Prop04.lean`). That a triangle laid down elsewhere is still equal to the triangle it was is an assumption of the rule. It is not proved, and the rule is no proof that moving a figure keeps its area.

The certificate names the assumption: I.4, and every entry that rests on it, carries the words "superposition, keeping area". The words name the area; the base and the angles come from the rule as well. The row records steps, not an immediate proof of all of I.4: the coincidence of the rays and third corner `F'` with `F` is I.4's own work. The audit lemma `I_4_steps` ([`Audit.I_4_steps`](../../Audit/Overlaps.lean)) takes that coincidence as given and gives the four equalities from the rule alone.

### I.8

Euclid applies the triangle ABC to the triangle DEF, so that B is on E and BC on EF, and
the point C falls on F because BC is equal to EF. He shows by I.7 that the sides BA, AC
then coincide with ED, DF, "so that the angle BAC will also coincide with the angle EDF,
and will be equal to it." The figure moved is again still called ABC.

Our rule of superposition lays ABC down hypothetically with B on E and C on F (`‖E F‖ = ‖B C‖`), on the same side of EF as D (`SameSide G D L`), keeping its sides and its angles: the corner laid down is a point G with EG equal to AB, FG equal to AC and the angle EGF equal to the angle BAC. I.7 then shows that G is D, and the kept angle gives the conclusion (`Prop08.lean`, "The angle BAC was kept as the angle EGF"). That a triangle laid down elsewhere keeps its angles is an assumption of the rule, the same one that keeps its area in I.4. The row records a step, not an immediate proof of I.8: that the corner laid down is D is I.7's work, applied in I.8's proof. The audit lemma `I_8_angle` ([`Audit.I_8_angle`](../../Audit/Overlaps.lean)) takes that G is D as given and
gives the angle from the rule alone.

### I.4 and I.8

Over the other axioms, the rule of superposition is exactly as strong as I.4 and I.8
together. The edition proves both propositions with the rule.
The audit lemma superposition_of_I4_I8 ([`Audit.superposition_of_I4_I8`](../../Audit/TiedRule.lean)) proves the reverse implication,
taking the two propositions as hypotheses with their complete statements. I.8 supplies
the contained angle in the three-side case; I.4 supplies the base, remaining angles and
area, so F itself satisfies the placement premise. No point is constructed by the rule.

This row records the whole rule's tie to the two propositions. The I.4 and I.8 rows record
separately what the rule supplies in each proof: at I.4 the kept base, angles and area, which enter Euclid's
coincidence argument, and at I.8 the kept angle. Equivalence with the pair does not make
either proposition an immediate consequence in the catalogue's sense: their proofs still
establish the coincidences.

### III.1

Euclid's Definitions I.15 and I.16 speak of the centre of a circle as of something every
circle has, and III.1 finds it. Our rule `exists_centre` assumes that every circle has a
centre. It is an assumption, kept as Euclid's presupposition, and nothing in the edition
proves it.

III.1's construction receives a circle and two points A, B of it, with no centre supplied.
It bisects AB at D, draws DC at right angles and through to E, and bisects CE at F. The
rule enters twice. Inside the construction, the proof that D is within the circle, which
the straight line through D needs if it is to meet the circle on both sides, takes a
centre from the rule; that centre supplies none of the constructed points. And the
reductio takes its supposed centre G from the rule. The rule gives bare existence; the
construction, and the proof that F is the centre, are III.1's work. But because that proof
uses the rule, III.1 does not establish that a circle has a centre from weaker
assumptions.

Later proofs that need a centre their statement does not give take it from III.1 or
straight from the rule; in either case the rule is in their lists.

## Reach that is not a row

**I.5 and superposition.** The rule of superposition, used as I.4 uses it,
would give I.5's equal base angles by Pappus' argument: for AB equal to AC, compare ABC
with ACB. Pappus applies I.4 to the one triangle, taken as ABC and as ACB (Heath, vol. 1, p. 254); the
derivation here applies the rule of superposition itself, as I.4's own proof does, and cites no proposition. It is Euclid's own
principle of superposition reaching as far as I.4's statement already does, so it is not
a row. That the rule is called directly only in I.4 and I.8 is a policy of the edition,
checked by `v1 prove` ([`Certificate/ReleaseI.lean`](../../Certificate/ReleaseI.lean), condition L4),
not a logical limit of the rule. The audit lemma I_5_pappus (`Audit.I_5_pappus`, in
[`Audit/Overlaps.lean`](../../Audit/Overlaps.lean)) checks this derivation.

## No longer overlaps

These were rows, or were found on 14 November 2026, and are closed. Each is told in full,
with its dates, in the history, which is not shipped in this public cut.

| What it was | What it is now |
|---|---|
| <a name="iii5"></a><a name="iii6"></a>III.5 and III.6, given at once by the rule that circles with one centre and equal radii are one circle (System E's Diagram-segment 2) | The rule is deleted (14 November 2026). "The same circle" is defined: `SameCircle`, two circles that have the same points. That two circles which meet and are not the same circle have no common centre is proved, by Euclid's straight line from the supposed centre: Heath's combined III.5 and III.6 (vol. 2, p. 12), `Prop6.combined`. See [below](#iii5-and-iii6-the-short-proof-that-remains) |
| III.10's last step, which reached the same rule through a bridge from meeting to cutting, and was not declared | III.10 ends by the combined III.5 and III.6, for circles that merely meet, and concludes that the circles are the same circle. Nothing beneath it gives III.5 |
| I.4's area step, supplied by a rule that two triangles matching in every side and angle are equal in area (System E's Metric 9) | The rule is deleted (14 November 2026). The assumption is now part of superposition, and named: the [I.4](#i4) row above |
| III.5, III.6, III.11, III.12 and III.13, whose words "cut" and "touch" were read of the whole circles, and so supplied facts of the figure that Heath says must be proved (vol. 2, pp. 3, 25 to 29) | "Cut" and "touch" are read at the point, as Heath reads Definition III.3 (vol. 2, p. 3), and what the whole-circle clauses supplied is proved |
| III.21 in every case, in four lines from III.20 stated for an angle at the centre of any size | III.20 is Euclid's own proposition, for the angle at the centre he means; the form for an angle of any size is a companion proved after III.21, before III.22 (`Elements/BookIII/CentreAngles.lean`) |
| <a name="i2-and-i3"></a><a name="i23"></a>I.2, I.3 and I.23, each with a step supplied by an existential rule of superposition | The rule gives no point. Since 15 November 2026, by the owner's decision of that day, it is an elimination rule tied to a given second triangle: where two triangles have two sides and the contained angle equal, or the three sides, a proof may suppose the one applied to the other, and the rule returns only an equality of two magnitudes of the given figure, never a placed corner. The rule was first restricted so on 20 October 2026; the plain placement that stood in its place on 14 November 2026 returned the corner laid down |
| I.7 and Circle 4; I.13's right-angle case and Diagram-angle 3; III.1's corollary and Generalities 2; III.2 and Circle 2 and Circle 3; III.6's contact without and Generalities 3; III.5 and Diagram-segments 3 and 4 | Each rule is a theorem, proved from the remaining axioms (19 to 26 October 2026), Circle 2 and Circle 3 after III.2 from III.2 itself |
| I.47 and Metric 5, that no angle exceeds two right angles | I.47 takes the bound from I.13 (28 October 2026); the rule, used by no proof, is deleted (14 November 2026) |

### III.5 and III.6: the short proof that remains

No assumption gives III.5 or III.6 any longer. A short proof remains, and it is Euclid's
own. Suppose two circles that meet at a point have one centre. By Definition I.15 every
point of the one is as far from that centre as the common point is; and a point at that
distance from the centre is on the other circle (`on_circle_of_len_eq`, Book Zero's
converse of Definition I.15). So the circles have the same points, and are not two
circles. This takes four lines, from any reading of "cut" or "touch" that says "two
circles".

The converse of Definition I.15 is a theorem, not an assumption. It is proved by the
straight line from the centre through the point, produced to meet the circle, where the
less would be equal to the greater: the argument of III.5. So the short proof is Heath's
combined proposition, "If two circles have the same centre and one point in their
circumferences common, they must coincide altogether" (vol. 2, p. 12), with Euclid's
straight line drawn once, early. No wording of "cut" can avoid it while "two circles"
means two circles that do not have the same points.

## Near misses

A near miss is a short route to a proposition's conclusion that is not an overlap with an
assumption.

- **Representation and scope.** A circumference is measured by twice the angle standing on
  it, a definition, not a rule, and the measure has no radius in it. So the measure clause
  of III.24's companion `Prop24.equalCircles` follows from its angle hypothesis alone, and
  the equal measures of III.26, and the conclusion of III.27's companion
  `Prop27.of_measure`, hold without the equal circles their statements assume.
  `Audit.III_24_measure`, `Audit.III_26_any` and `Audit.III_27_any` prove each so, with
  their axioms pinned. III.24 itself concludes that the segments coincide, and III.26 and
  III.28 that the circumferences coincide too, which needs the equal bases and the equal
  circles. These belong to the review records, under `[representation]` and `[statement]`.

- **III.30, by the same measure.** I.4 makes the angles DAB and ABD equal, and they stand
  on the halves DB and AD. Each half is measured by the angle standing on it, taken twice,
  so the halves are equal in measure. Euclid goes instead from the equal straight lines
  AD and DB, by III.28. `Audit.III_30_measure` proves III.30 by the measure, with its own
  statement and its axioms pinned; it cites III.21, so it is a near miss of the measure,
  not of a rule. Our III.30 follows Euclid, by III.28.

- **III.11 and III.12, from contact at the point** (25 October 2026, #126; restated 14
  November 2026). III.11 and III.12 are now stated for circles that touch at a point,
  Definition III.3 read there as Heath prefers (`TouchesInternallyAt`,
  `TouchesExternallyAt`), and proved under Euclid's sentences; the figure facts his proofs
  read from the diagram are proved before them, by Heath's three common points and III.10
  (`Touching.internal_within`, `Touching.external_apart` in
  `Elements/BookIII/Touching.lean`). No rule gives either proposition. The earlier proofs
  of the same conclusions by I.24 at a centre, which stood after III.13 as steps of its
  companions, are removed: the conclusions are III.11 and III.12 themselves. One
  comparison of that kind remains in the route, and is named where it stands: the place
  of Heath's crossing point is proved by I.25 at a centre (`Touching.crossing_far`,
  `Touching.crossing_near`), and in Euclid's own figure, with the point of contact off the
  line of centres, that comparison does the work. So this is still a matter of route, not
  an overlap with a rule.

## How the rows were found

The first rows came from reading: an early outside review pointed
out that System E's Circle 2 states III.2, and asked for this catalogue; later readings
added the superposition rows and corrected how each rule enters. In the private development
repository (not shipped in this public cut), a sweep read every rule
against every statement, and a mechanical screen (`Audit/screen.py`)
had Lean try each statement against the rules, alone and in pairs. That screen, the record
of its runs and the overlap history log (`docs/reports/overlaps-history.md`) live in the
private repository and are not shipped in this public cut; the screen is not a CI or release
check, and this report gives no result of it. The
compiled Lean audit lemmas in [`Audit/`](../../Audit/Overlaps.lean), built and checked by
`lake build Audit` and `v1 prove`, are the machine-checked overlap artifacts shipped here.

The rows that closed on 14 November 2026 were found by cold readings of the edition
against Heath's text and notes, each tested in Lean: a short derivation of the
proposition's conclusion from the rule, or from the definition, with the axioms Lean
reports for it.

## Keeping it current

`lake build Audit` (also run and audited by `v1 prove`) compiles the audit lemmas of [Audit/](../../Audit/Overlaps.lean) and
checks their pinned axioms; the library is not in the default build, and nothing imports
it. If a statement or a rule changes so that an audit lemma stops compiling, what it
pinned is out of date. A row is added here when an assumption is found to state a
proposition, give it at once or supply a step of it; a row that closes moves to "No
longer overlaps".
