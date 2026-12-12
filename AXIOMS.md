# The axioms

Everything proved in Books I to III rests on 42 axioms, and this page lists them all. Five are Euclid's
postulates. One is his definition of a circle. Thirty-six are tacit rules: what Euclid reads off his
figure, or takes from the meaning of his words, without saying so; one of them, that a circle has a
centre, is what his Definitions I.15 and I.16 already say, and we state it because our word for a circle
is primitive. For every proposition Lean reports which of the 42 its proof rests on, and the
proposition's page shows the list.

Three things are not counted among them.

- **The Common Notions** are theorems here: 1, 2 and 4 follow from equality, 3 and 5 from the laws of
  magnitude below.
- **The words** are primitive. Point, straight line, circle, centre, on a straight line, on a circle, inside,
  between, the same side, magnitude, nothing, length, angle, area, the right angle, and the adding and
  comparing of magnitudes: seventeen words with no definition. All that is known of them is what the axioms say.
- **Lean's own three foundations** (`propext`, `Classical.choice`, `Quot.sound`) lie beneath the proofs
  and are Lean's, not Euclid's.

The set is meant to be frugal, not minimal. Each tacit rule is meant to say as little as the others allow,
and forty-six more tacit rules are theorems here, proved from the 42. Whether any of the 42 could be spared is
left to Lean, after the release (section 3).

In the private development repository (not shipped in this public Book I cut), the formal model (`model/`) has Lean check that the ordinary plane satisfies every axiom of the
lock, all 42, the elimination rule of superposition of 15 November 2026 (section 2) among them
(`model_exists`). Under that check, the 42 cannot contradict one another unless Lean's logic and Mathlib's construction
of the real numbers do. The model is kept there, and not shipped here, because it is a Lean package of its own,
built with Mathlib, while this edition has no dependency at all.

## 1. The 42

A rule's name is its name in Lean, in [`Elements/Foundations/`](Elements/Foundations). Its first use is
the first proposition whose proof rests on the rule, as [`Certificate/Facts.lean`](Certificate/Facts.lean)
computes it into [`facts.json`](facts.json) for the propositions of all three books (each entry's field
`axioms`). [CERTIFICATE.md](CERTIFICATE.md) in this cut shows the rows of Book I only, so the one first use
outside Book I, the centre rule's in III.1, is to be found in `facts.json`. Two marks stand
beside the rules.

- A small circle (°) after a first use: the proof reaches the rule through a lemma, a proved rule or a
  Common Notion, and does not name it in its own Lean.
- A dagger (†) before a name marks one of nine rules stated for this edition's primitive words or its
  form of superposition. Table A compares them with System E; the centre rule alone has no counterpart.

### Euclid's postulates (5)

1. `Postulate1`. A straight line can be drawn from any point to any other point. First used in I.1.
2. `Postulate2`. A finite straight line BC can be produced beyond C, and the new point may be taken clear
   of any finite list of points already in the figure. First used in I.1°.
3. `Postulate3`. A circle can be described with any centre A, passing through any other point B. First
   used in I.1.
4. `Postulate4`. All right angles are equal to one another: every right angle, in the sense of Definition
   I.10, is equal to the one magnitude we write ∟. First used in I.11.
5. `Postulate5`. If the straight line BC falls on the straight lines AB and CD, with A and D on the same
   side of it, and the angles ABC and BCD are together less than two right angles, then AB and CD,
   produced, meet on that side. First used in I.29.

Euclid first produces a straight line in I.2, and our I.2 calls on Postulate 2 there, as he does. I.1
already rests on it, through the proved rule that a circle's centre is inside the circle.

### The definition (1)

6. `Definition15`. Any two radii of a circle are equal. First used in I.1.

Euclid's Definition I.15 says that all the straight lines falling on a circle from its centre are equal.
A definition that asserts something is an assumption, so we count it as one.

### The tacit rules (36)

A tacit rule is on the list because a proof of Euclid's uses it. Many record a step that none of his
postulates, definitions or Common Notions states; the rule that a circle has a centre records what
Definitions I.15 and I.16 already say of a circle (vol. 1, pp. 153–154), which our primitive word does
not carry. Twenty-seven of the rules spell out assumptions that Heath's notes
point to; for the eight laws of magnitude his notes name the assumption and System E supplies the laws.
Nine, marked †, reflect choices in how we write the geometry: seven concern lengths, angles and areas,
one says that a circle has a centre, and one is our form of superposition.

I.1, the equilateral triangle, already rests on twenty of the thirty-six. I.2 brings one more, I.4 nine,
I.5 four and I.6 one. The last, that a circle has a centre, waits for III.1.

**Points to take (3).** Each rule lets the point be taken clear of any finite list of points
(Lean: [Constructions.lean:35](Elements/Foundations/Tacit/Constructions.lean#L35),
[38](Elements/Foundations/Tacit/Constructions.lean#L38),
[42](Elements/Foundations/Tacit/Constructions.lean#L42)).
The proved reductions still need distinct points: `Audit.exists_point_avoid` needs two points,
`Audit.exists_point_on_line_avoid` needs two on the given line, and
`Audit.exists_point_inside_circle_avoid` needs distinct centre and circumference points in addition
to the plain interior form (Lean: [Ties.lean:113](Audit/Ties.lean#L113),
[106](Audit/Ties.lean#L106), [332](Audit/Ties.lean#L332)).
None follows unconditionally from its plain form and the other 39 locked axioms: the singleton
counterexamples are `Audit.exists_point_plain_counterexample`,
`Audit.exists_point_on_line_plain_counterexample` and `Audit.exists_point_inside_circle_plain_counterexample`
(Lean: [Ties.lean:352](Audit/Ties.lean#L352), [362](Audit/Ties.lean#L362), [373](Audit/Ties.lean#L373)).
The regression kernel-checks all 39 remaining axioms under one singleton interpretation and checks
that the three list forms fail there, even though all three plain forms hold
(Lean: [r771-audit-test.lean:7](tests/r771-audit-test.lean#L7),
[40](tests/r771-audit-test.lean#L40), [81](tests/r771-audit-test.lean#L81)).
Postulates 1–3 describe joining, production and circle construction (Heath 1908, vol. 1, p. 154);
their Lean forms require distinct input points, so they cannot start production in that singleton
(Lean: [Postulates.lean:23](Elements/Foundations/Postulates.lean#L23),
[32](Elements/Foundations/Postulates.lean#L32), [40](Elements/Foundations/Postulates.lean#L40)).

7. `Tacit.exists_point`. There is a point. First used in I.2°.
8. `Tacit.exists_point_on_line`. Every straight line has a point on it. First used in I.4°.
9. `Tacit.exists_point_inside_circle`. Every circle has a point inside it. First used in I.1°.

**Straight lines and the order of points (4).** The figure shows which point lies between which. The
proofs say it.

10. `Tacit.line_unique`. Two different points lie on only one straight line. First used in I.1.
11. `Tacit.between_symm`. If B is between A and C, it is between C and A. First used in I.1°.
12. `Tacit.not_between_of_between`. If B is between A and C, then A is not between B and C. First used
    in I.1°.
13. `Tacit.between_cases`. Of three different points on a straight line, one is between the other two.
    First used in I.1.

**The sides of a straight line (4).** I.4 applies one triangle to another on a given side of a straight
line, and from there on the proofs must say on which side each point falls.

14. `Tacit.not_on_line_of_same_side`. A point on one side of a straight line is not on it. First used in
    I.4°.
15. `Tacit.same_side_trans`. Two points on the same side of a straight line as a third point are on the
    same side as each other. First used in I.4°.
16. `Tacit.pasch2`. A straight line that leaves L at A does not cross it again: if B is between A and C,
    with A on L and B off it, then B and C are on the same side of L. First used in I.4°.
17. `Tacit.lines_meet_of_opposite_sides`. A straight line joining points on opposite sides of L meets L.
    First used in I.4°.

**Circles (5).** I.1 describes two circles and takes the point where they cut one another. Nothing Euclid
has stated says that they do.

18. `Tacit.line_circle_between`. A straight line from a point inside a circle to a point outside it cuts
    the circle between them. First used in I.1°.
19. `Tacit.line_leaves_circle`. A straight line that goes on beyond a point inside a circle passes out of
    the circle. First used in I.1°.
20. `Tacit.circles_meet`. If each of two circles passes through a point inside the other, the circles cut
    one another. First used in I.1.
21. `Tacit.circles_meet_same_side`. Two circles that cut one another do so on each side of the straight
    line through their centres. First used in I.1.
22. † `Tacit.exists_centre`. Every circle has a centre. First used in III.1.

**Wholes and parts (4).** When a straight line, an angle or a triangle is cut in two, the whole is the
two parts together.

23. `Tacit.len_add_of_between`. If B is between A and C, then AB and BC together make up AC. First used
    in I.1.
24. `Tacit.angle_add_of_inside`. If D lies within the angle BAC, then BAC is made up of BAD and DAC.
    First used in I.4°.
25. `Tacit.area_add_of_between`. A triangle cut in two from a vertex is equal to the two triangles
    together. First used in I.5°.
26. `Tacit.on_line_of_area_eq_zero`. A triangle with no area has its corners on one straight line. First
    used in I.6°.

**Magnitudes (8).** Lengths, angles and areas are magnitudes: they can be added and compared, and nothing
more.

27. `Tacit.add_assoc`. In adding three magnitudes, it makes no difference which two are added first.
    First used in I.1°.
28. `Tacit.add_comm`. The order of adding does not matter. First used in I.1°.
29. `Tacit.add_zero`. Adding nothing changes nothing. First used in I.1°.
30. `Tacit.lt_irrefl`. No magnitude is less than itself. First used in I.1°.
31. `Tacit.lt_trans`. What is less than the less is less still. First used in I.1°.
32. `Tacit.lt_trichotomy`. Of two magnitudes of one kind, one is less, or they are equal, or the other is
    less. First used in I.1°.
33. `Tacit.not_lt_zero`. No magnitude is less than nothing. First used in I.1°.
34. `Tacit.add_lt_add_right`. If one magnitude is less than another, it is still less when the same is
    added to both. First used in I.1°.

**Names, and what is nothing (7).** Euclid writes AB or BA, the angle ABC or CBA, as he pleases. In Lean
each is a different expression until a rule says they are one. Three more rules say when a length, an
angle or an area is nothing.

35. † `Tacit.len_eq_zero_iff`. A length is nothing exactly when its two ends are one point. First used in
    I.1°.
36. † `Tacit.len_symm`. The straight line AB is the straight line BA. First used in I.1.
37. † `Tacit.angle_symm`. The angle ABC is the angle CBA. First used in I.4.
38. † `Tacit.angle_eq_of_same_rays`. An angle is the same when its arms are named through other points of
    the same two rays. First used in I.5°.
39. † `Tacit.same_ray_of_angle_eq_zero`. If the angle BAC is nothing, C lies on the ray from A through B.
    First used in I.4°.
40. † `Tacit.area_rotate`. The triangle ABC is the triangle CAB. First used in I.5°.
41. † `Tacit.area_eq_zero_of_collinear`. Three points on one straight line make no triangle: its area is
    nothing. First used in I.5°.

**Superposition (1).** Section 2 tells it.

42. † `Tacit.superposition`. Let ABC and DEF be triangles in which DE is equal to AB and FD to CA, and
    either the angle EDF is equal to the angle BAC or EF is equal to BC. To prove two magnitudes equal, a
    proof may act as though the triangle ABC had been applied to DEF, A on D and B on E, its third corner
    on F's side of DE, with its sides, its angles and its area kept. The rule gives no point. First used
    in I.4.

## 2. Superposition

Twice in Book I, in I.4 and I.8, Euclid applies one triangle to another and reasons from the parts that
coincide. Nothing in his postulates lets a figure be moved. Heath's note on I.4 lists what the proof
really assumes, and the last thing on his list is an axiom for the two remaining angles and the base
(vol. 1, pp. 249–250); [I.4's commentary](book/I/04.md) quotes him.

Our rule 42 is that axiom, said as Euclid's own act. Its statement in Lean is in
[`Tacit/Superposition.lean`](Elements/Foundations/Tacit/Superposition.lean). In words:

- **When it applies.** Two triangles, ABC and DEF, are given, with DE equal to AB and FD to CA, and
  either the angle EDF equal to the angle BAC, which is the case of I.4, or EF equal to BC, which is the
  case of I.8.
- **What it allows.** To prove that two magnitudes are equal, a proof may act as though the triangle ABC
  had been applied to the triangle DEF: A on D, B on E, and the third corner somewhere on F's side of DE.
  I.8 applies the rule with the triangles named BCA and EFD: B on E, C on F, and the remaining corner
  on D's side of EF.
- **What it assumes.** That a triangle applied is still the same triangle. Its three sides, its three
  angles and its area are kept, and no proof supplies them.
- **What it gives.** An equality between two magnitudes fixed beforehand, and no point. The remaining
  corner is supposed inside the argument and is gone when the argument ends.
- **What it leaves to the proof.** Where that corner falls. I.4 shows that it is F, by two reductions to the
  impossible where Euclid gives only a "because" (a departure its page names), and I.8 that it is D, by
  I.7, as Euclid does; Common Notion 4 then carries the kept parts over to the triangle DEF. Nor does the rule
  give the straight line DE: cutting off a length is I.3's work, and I.4 and I.8 have their DE given.
- **Where it is used.** Only the proofs of I.4 and I.8 name the rule, and its statement fits only their
  two cases. Of the 99 propositions, 93 rest on it, all but those two through I.4 or I.8; I.1, I.2, I.3,
  I.22, III.5 and III.6 do not.

**How strong it is.** I.4 and I.8 follow from it by the proofs just described. And it follows from them: in
[`Audit/TiedRule.lean`](Audit/TiedRule.lean) Lean proves the rule's statement from the statements of I.4
and I.8, taken as hypotheses (`superposition_of_I4_I8`), and the axioms it lists beneath that proof do not
include the rule. So, beside the other 41 axioms, the rule is exactly as strong as I.4 and I.8 together:
it assumes side-angle-side and side-side-side, no more and no less, in the form of Euclid's act. I.4 and
I.8 are still theorems, and what their proofs earn is the coincidence: the corner laid down is F in
I.4 and D in I.8.

David Hilbert assumed side-angle-side for the two remaining angles, proved the base from it, and showed
that his other axioms cannot prove it (*The Foundations of Geometry*, translated by E. J. Townsend, 1902,
pp. 15, 17 and 32 of its second printing, 1910). Heath judged it as well to assume the whole of the
theorem, since one superposition suggests both of its parts alike (vol. 1, p. 230). Our rule keeps the
whole: all three sides, all three angles and the area.

System E meets the same two proofs and weighs three ways through them. The first is to add rules that
construct the moved triangle:

> These new
> construction rules would certainly allow us to carry out the proofs of Propositions I.4 and I.8, but the solution is
> not at all satisfying: Euclid takes great pains to derive the fact that one can carry out constructions like these,
> using Propositions I.4 and I.8 along the way.

(Avigad, Dean and Mumma, section 3.7, p. 32.)

The second is to assume the two propositions:

> A second possibility is simply to add Propositions I.4 and I.8, the SAS
> and SSS properties, as axioms. But, once again, this is not a satisfactory solution, since it fails to explain why
> Euclid takes the trouble to prove them.

(Avigad, Dean and Mumma, section 3.7, p. 32.)

The third is theirs:

> Our formulation of E provides a third, more elegant solution. What
> superposition allows one to do is to act as though one has the result of doing the constructions above, but only for
> the sake of proving things about objects that are already present in the diagram. In proof-theoretic parlance,
> superposition is used as an elimination rule: if you can derive a conclusion assuming the existence of some new
> objects, you can infer that the conclusion holds without the additional assumption. In Euclid's case, one is barred,
> however, from using the assumption to construct new objects.

(Avigad, Dean and Mumma, section 3.7, p. 32.)

Our rule is of the third kind, and follows theirs. It differs in four ways.

1. **It is one rule.** System E has two, one for each of Euclid's cases; ours names the two cases in one
   statement.
2. **It is tied to a triangle that is given.** In System E the bar on constructing is kept by the shape
   of its proofs. Ours asks as well for the second triangle, with Euclid's equal parts, before it lets
   anything be supposed.
3. **It keeps the whole triangle.** System E has a rule for each of Euclid's cases, each keeping a part
   of the triangle, and a rule of its own, Metric 9, then gives the area. Ours keeps the sides, the
   angles and the area together, and has no Metric 9.
4. **It takes DE as given.** System E's rules lay B on the straight line themselves; ours asks that DE
   be equal to AB already.

The rule does not set a triangle on a given straight line, equal in all its parts to a given one. The
first of the three passages says where Euclid does that work, with I.4 and I.8 along the way; our I.22
constructs a triangle out of three given straight lines.

## 3. Could the 42 be fewer?

Lean proofs of whether each of the 42 is independent of the others will follow the release, and until
they are in this repository the page claims of no axiom that it is independent. The three
counterexamples of section 1 are not such a claim: they show, by one interpretation in which all three
fail together, that the three rules for taking a point do not follow from their plain forms and the
other 39 axioms, and they leave open whether any one of the three follows from the other 41, the other
two among them.

## 4. Our set beside System E

System E is the formal system of Jeremy Avigad, Edward Dean and John Mumma for the *Elements*. Its paper
numbers 74 rules; with its two rules of equality there are 76, and with the three laws of magnitude it
gives without numbers, 79 entries. Rule numbers, sections and pages here are those of the arXiv text
(arXiv:0810.4315, version 3). "Intersections" are its construction rules (section 3.3) and "Intersection"
its diagram rules (section 3.4). That text misprints five of the rules our tables use, and prints a sixth
that is false; section 5 names the six and corrects them, and the tables read each as corrected there.

**In short.** Every one of the 79 entries has its place here. 33 are theorems, 5 hold by the meaning of
our words, 2 are logic, and 39 are assumed, in whole or in part, by 41 of our 42 axioms. The 42nd, that
every circle has a centre, is ours. So every rule of System E that a proof of ours in Books I to III uses
is here as an axiom, a theorem or a definition. Four things that System E assumes are not taken, and two
things are ours; both lists follow the tables.

**Table A: each of ours, and the rule of System E it answers to.** The second column names the entry by
its group and number in the paper, as most of our docstrings in Lean do.

| Ours | System E | How they stand |
|---|---|---|
| `Postulate1` | Lines and circles 1 | the same |
| `Postulate2` | Points 4 | ours says less |
| `Postulate3` | Lines and circles 2 | the same |
| `Postulate4` | Diagram-angle 3, one half | a part |
| `Postulate5` | Diagram-angle 5, corrected | the same |
| `Definition15` | Diagram-segment 3, one half | a part |
| `Tacit.exists_point` | Points 1 | ours says less |
| `Tacit.exists_point_on_line` | Points 2 | ours says less |
| `Tacit.exists_point_inside_circle` | Points 8 | ours says less |
| `Tacit.line_unique` | Generalities 1 | the same |
| `Tacit.between_symm` | Between 1, the first of its four conclusions | a part |
| `Tacit.not_between_of_between` | Between 1, the last of its four conclusions | a part |
| `Tacit.between_cases` | Between 6 | the same |
| `Tacit.not_on_line_of_same_side` | Same side 3 | the same |
| `Tacit.same_side_trans` | Same side 4 | the same |
| `Tacit.pasch2` | Pasch 2 | the same |
| `Tacit.lines_meet_of_opposite_sides` | Intersection 1 | the same |
| `Tacit.line_circle_between` | Intersections 4 | the same |
| `Tacit.line_leaves_circle` | Intersections 5, a part | ours says less |
| `Tacit.circles_meet` | Intersection 5 | the same |
| `Tacit.circles_meet_same_side` | Intersections 8 | the same |
| `Tacit.exists_centre` | none | ours alone |
| `Tacit.len_add_of_between` | Diagram-segment 1 | the same |
| `Tacit.angle_add_of_inside` | Diagram-angle 2, corrected, one half | a part |
| `Tacit.area_add_of_between` | Diagram-area 2, one half | a part |
| `Tacit.on_line_of_area_eq_zero` | Diagram-area 1, one half | a part |
| `Tacit.add_assoc` | magnitudes, first law: associative | a part |
| `Tacit.add_comm` | magnitudes, first law: commutative | a part |
| `Tacit.add_zero` | magnitudes, first law: identity 0 | a part |
| `Tacit.lt_irrefl` | magnitudes, second law: irreflexive | a part |
| `Tacit.lt_trans` | magnitudes, second law: transitive | a part |
| `Tacit.lt_trichotomy` | magnitudes, second law: any two comparable | a part |
| `Tacit.not_lt_zero` | magnitudes, second law: least element 0; Metric 2, Metric 7 and half of Metric 5 are instances | a part |
| `Tacit.add_lt_add_right` | magnitudes, third law | the same |
| `Tacit.len_eq_zero_iff` | Metric 1 | the same |
| `Tacit.len_symm` | Metric 3 | the same |
| `Tacit.angle_symm` | Metric 4, corrected | the same |
| `Tacit.angle_eq_of_same_rays` | Diagram-angle 4 | the same |
| `Tacit.same_ray_of_angle_eq_zero` | Diagram-angle 1, one half | a part |
| `Tacit.area_rotate` | Metric 8, its first equation | a part |
| `Tacit.area_eq_zero_of_collinear` | Metric 6 and one half of Diagram-area 1 | merged |
| `Tacit.superposition` | Superposition 1 and 2, with Metric 9's work | merged |

Of the 42, 18 are the same rule; 16 are a part of an entry that says several things; 5 say less than
their rule; 2 merge two rules or more; and 1 is ours alone. "Corrected" marks a rule read as section 5
corrects it.

**Table B: System E's 79 entries, and how each stands here.**

| Group of System E (section of the paper) | Entries | Assumed | Part assumed, part proved | Proved | By meaning | Logic |
|---|---:|---:|---:|---:|---:|---:|
| Construction: Points (3.3) | 9 | 3 | 1 | 5 | 0 | 0 |
| Construction: Lines and circles (3.3) | 2 | 2 | 0 | 0 | 0 | 0 |
| Construction: Intersections (3.3) | 9 | 2 | 1 | 1 | 5 | 0 |
| Diagram: Generalities (3.4) | 4 | 1 | 0 | 3 | 0 | 0 |
| Diagram: Between (3.4) | 7 | 1 | 1 | 5 | 0 | 0 |
| Diagram: Same side (3.4) | 5 | 2 | 0 | 3 | 0 | 0 |
| Diagram: Pasch (3.4) | 4 | 1 | 0 | 3 | 0 | 0 |
| Diagram: Triple incidence (3.4) | 3 | 0 | 0 | 3 | 0 | 0 |
| Diagram: Circle (3.4) | 4 | 0 | 0 | 4 | 0 | 0 |
| Diagram: Intersection (3.4) | 5 | 2 | 0 | 3 | 0 | 0 |
| Equality (3.4) | 2 | 0 | 0 | 0 | 0 | 2 |
| Magnitudes, the three laws (3.5) | 3 | 3 | 0 | 0 | 0 | 0 |
| Metric (3.5) | 9 | 6 | 2 | 1 | 0 | 0 |
| Transfer: Diagram-segment (3.6) | 4 | 1 | 1 | 2 | 0 | 0 |
| Transfer: Diagram-angle (3.6) | 5 | 3 | 2 | 0 | 0 | 0 |
| Transfer: Diagram-area (3.6) | 2 | 1 | 1 | 0 | 0 | 0 |
| Superposition (3.7) | 2 | 2 | 0 | 0 | 0 | 0 |
| **All** | **79** | **30** | **9** | **33** | **5** | **2** |

The third column counts an entry that one or more of our axioms state, or the part of it that we take.
The fourth counts an entry of which we assume one part and prove another: Points 2, Between 1,
Intersections 5 (we assume that the straight line, already produced beyond the point, leaves the circle, and
prove where it meets it), Metric 5 and 8, Diagram-segment 3, Diagram-angle 2 and 3, and Diagram-area 2.
The fifth counts an entry proved here. Two of its 33, Metric 9 and Diagram-segment 2, are rules we do
not take, and each is counted for what we prove in its place, as told below. So the nine entries of the
Metric row are Metric 1, 2, 3, 4, 6 and 7 in the third column, Metric 5 and 8 in the fourth, and Metric 9
in the fifth. The sixth counts the five
construction rules that only name a point where two things meet: with us, that two circles cut one
another already means that there is such a point. The seventh is the two rules of equality, which are
Lean's own. Six entries are counted as section 5 corrects them: Points 6, Intersection 4, Metric 4,
Diagram-segment 4, and Diagram-angle 2 and 5.

**What System E assumes and we do not take.** Four things. Two are parts of an entry, each counted in
the table where the rest of it stands: one half of Diagram-angle 1 is assumed, so the entry is in the
third column, and Metric 5 is in the fourth. Two are whole entries, Metric 9 and Diagram-segment 2, in
the fifth column. No proof of ours in Books I to III uses any of the four.

*Metric 9*, that triangles equal in all their sides and angles are equal in area. The paper says what it
is for:

> Once Euclid has proved two triangles congruent (that is, once he has shown
> that all their parts are equal), he uses the fact that they have the same area, without comment. The last axiom simply
> makes this explicit.

(Avigad, Dean and Mumma, section 3.5.)

Our rule of superposition keeps the area of the triangle it supposes applied, and that is the one
equality of areas we assume for a moved triangle. I.4 then concludes it of any two triangles with two
sides and the contained angle equal, and triangles equal in all their sides and angles are such
triangles. On that proof (`BookI.Prop4`) the table counts Metric 9 as proved. The rule itself has left
our axioms, and no theorem here bears its name. System E's rule asks nothing of its points beyond the
six equalities; I.4 asks that each figure be a triangle, three points not on one straight line
(`Triangle`), and where the points are on one straight line no theorem here gives the equality of
areas. So Metric 9 is proved here in a weaker form.

*Diagram-segment 2*, that circles with one centre and equal radii are one circle. We never make two
circles one. We prove that they have the same points, and Euclid's III.5 and III.6 are proved, not
assumed. The paper says of its own rule:

> Euclid, however, feels that it is at least
> conceivable that two distinct circles with equal radii be constructed from the same center, for in Proposition III.5
> he proves that such a configuration is impossible. From this result Rule 2 then follows immediately. Thus, with
> Proposition III.5 Euclid requires a proof for something which one can assume without proof in E.

(Avigad, Dean and Mumma, section 4.3.)

*One half of Diagram-angle 1*, that a point on the same ray makes the angle nothing. We assume the other
half (`Tacit.same_ray_of_angle_eq_zero`).

*Metric 5's upper bound, for a straight angle*, that no angle is greater than two right angles. For an
angle of a triangle we prove it, after I.13.

**Where ours says less.** Fourteen entries are met here in a weaker form. The nine rules for taking a point
let the new point be kept clear of points, lines and circles already in the figure; ours keep it clear
of a finite list of points. Circle 4 is proved for two circles that do not have the same points.
Diagram-segment 2, Metric 9, Diagram-angle 1 and Metric 5 are as above.

**What we have and System E does not.** Two things.

*Every circle has a centre* (`Tacit.exists_centre`). In System E a circle may be given with no centre
named, and III.1 then finds one:

> The fact that we use a relation symbol rather than a function symbol to pick out the center of a
> circle makes our formalization of Proposition III.1 as ∃a. center(a, γ) perfectly natural

(Avigad, Dean and Mumma, section 4.2.)

Our III.1 follows Euclid's construction, and two of its steps take a centre from this rule. The overlap
catalogue's III.1 row says so ([docs/reports/overlaps.md](docs/reports/overlaps.md#current-overlaps)).

*The area kept by superposition*, as above: a clause of our rule 42, where System E has Metric 9.

## 5. Misprints in System E's text

The arXiv text prints five of the rules our tables use with a misprint, and a sixth that is false as
printed. The tables read each as corrected here, and our Lean states each in its corrected form. We have not
seen the journal's print, and the corrections do not rest on it.

1. **Points 6**, "Let a be a point on the side of L opposite b", concludes that "a is on the same side of L
   as b". It should conclude that a and b are *not* on the same side of L, as its own first line says and
   as Intersections 9 concludes. As printed it would only repeat Points 5.
2. **Diagram-angle 5**, Euclid's Postulate 5, supposes that "a and d are on the same side of N". But d is
   on N, and a point on one side of a straight line is not on it (Same side 3), so as printed the rule
   could never be used. It should say *the same side of M*: M is the straight line through b and c, which
   falls on L and N, and the paper itself says that the postulate "specifies the side of M on which e
   lies".
3. **Metric 4** reads "a ≠ b and a ≠ c imply ∠abc = ∠cba." The vertex is b. Where a is c, the two angles
   are one and need no condition; where c is b, the angle has an arm of no length, which the paper gives
   no meaning. It should read *a ≠ b and b ≠ c*, as our `Tacit.angle_symm` does.
4. **Diagram-angle 2** supposes "a ≠ q", and q stands nowhere else in the rule. It should be *a ≠ b*: the
   angle is bac, and Diagram-angle 1 supposes "a ≠ b, a ≠ c" for the same angle.
5. **Diagram-segment 4** has "and" where it means *then*, as Diagram-segment 3 has it.
6. **Intersection 4** is false as printed: "If a is on or inside α, b is on or inside α, a is inside β,
   and b is outside β, then α and β intersect." It fails when β is a small circle lying wholly inside α,
   with a inside β, and b inside α but outside β. LeanEuclid's authors found this and
   asked that a be *on* α. Ours is that form, and is proved (`Tacit.circles_meet_of_on_inside_outside`).

## 6. Thanks, and how we follow

Our tacit rules follow System E: Jeremy Avigad, Edward Dean and John Mumma, "A formal system for Euclid's
*Elements*", *The Review of Symbolic Logic* 2(4), 2009, pp. 700–768. Their paper worked out, rule by
rule, what Euclid reads off a diagram, and our list of tacit rules begins from theirs. The names on our
pages, "Pasch 2", "Intersection 5", "Diagram-angle 4", are their names, and the form of our rule of
superposition, an elimination rule, is their idea. We read the paper beside LeanEuclid, by Logan Murphy,
Kaiyu Yang, Jialiang Sun, Zhaoyu Li, Anima Anandkumar and Xujie Si, which carried System E into Lean. We
took its corrections, and the three sides and three angles that our rule of superposition keeps follow
its combined form. Thank you all.

We follow System E in its words and in the shape of its rules, and we do not copy it. System E was built
to model each step that Euclid takes, and its authors remark that this leaves some rules that follow from
others:

> We close this section by noting that there is some redundancy
> in our construction rules. For example, the circle intersection rules 8 and 9, which are somewhat complex, could be
> derived as theorems from the more basic rules.

(Avigad, Dean and Mumma, section 3.3, p. 23.)

Our aim is narrower: to assume as little as the proofs of Books I to III allow. So ours parts from theirs
in five ways.

1. **Rules of theirs are theorems here.** 33 of the 79 entries are proved, Pasch 1, 3 and 4, the three
   rules of triple incidence and the four Circle rules among them, and 9 more are proved in part.
2. **Euclid's postulates stay postulates.** Where a rule would make a postulate provable, we weaken the rule
   and keep the postulate. System E's Intersections 5 produces a straight line as far as a circle; ours
   (`Tacit.line_leaves_circle`) asks that the line already go on beyond the point, which is Postulate 2's work.
3. **Each rule is meant to say as little as the others allow.** Where System E states a rule both
   ways, we assume the half the proofs use and prove the other half where we can. Metric 1 and
   Diagram-area 1 are assumed both ways; Diagram-segment 4 is proved both ways.
4. **Superposition is one rule, tied to Euclid's two cases, and it keeps the area,** as section 2 tells.
5. **Two things are ours, and four of theirs are left out,** as section 4 tells.

Where our reading of a rule is wrong, the fault is ours and not theirs.
