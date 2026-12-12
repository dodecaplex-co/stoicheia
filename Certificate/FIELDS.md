# facts.json: the fields

`lake env lean Certificate/Facts.lean` writes `facts.json` from Lean's own environment,
and `v1 prove` / `v1 reads` read it in this public Book I cut alongside
[`Certificate/ReleaseI.lean`](ReleaseI.lean) and [`Certificate/axioms.lock`](axioms.lock),
and `v1 render` writes the pages, `CERTIFICATE.md` and `GRAPH.md` from it.
In the private development repository (not shipped in this public cut), `scripts/check_fidelity.py`,
`scripts/render.py`, `scripts/review_stamp.py`, and `tests/certificate_expectations.json` also
consume `facts.json`; none of those scripts or test fixtures are included here. This page
describes the schema of `facts.json` across the development repository and this cut.

Brief 0005 (stage 1a-1c) adds porisms and companions as entries of their own, a printed
statement for every entry, and the axioms' exact statements. Every key that existed
before keeps its name and its form, and for the 99 propositions its meaning, except
where a cell below says otherwise.

## References

Every entry has a `ref`, written one way:

| Ref | Names | Lean declaration |
|---|---|---|
| `"I.15"` | the proposition | `Elements.BookI.Prop15` |
| `"I.15 Por."` | its porism | `Elements.BookI.Prop15.porism` |
| `"I.40 join"` | a companion theorem beside it (stage 2 on) | `Elements.BookI.Prop40.join` |

`heath.parse_ref` takes a reference apart into `(book, n, kind, name)`, and
`heath.prop_key` sorts references: by book, then number, then the proposition, its
porism, its companions. Heath's porisms are the paragraphs `heath.heath_porisms()` finds;
in Books I-III, I.15, III.1 and III.16.

## The top level

| Key | Type | Meaning |
|---|---|---|
| `lean_version` | string | The Lean that computed the certificate. |
| `propositions` | list of entries | One entry for every proposition, porism and companion (below). |
| `axiom_modules` | object, name to module | Every axiom this project declares, and every other axiom an entry rests on, with the module that declares it. Lean's `propext`, `Classical.choice`, `Quot.sound` and `sorryAx` are not listed. |
| `opaque` | list of names | Every `opaque` constant this project declares. |
| `axiom_types` | object, name to string | **New.** The printed statement of every axiom in `axiom_modules`, with exactly the same keys. 87 at commit d040117. |
| `vocabulary` | object, name to string | **New.** Every definition, instance, theorem, opaque, inductive type, structure, constructor and recursor of this project that the statement of an axiom, or of an entry, reaches (below). |
| `proved_rules` | object, name to list of names | **New** (20 October 2026). Every theorem this project declares in `Elements.Tacit`, found in Lean's environment, with the axioms `collectAxioms` finds beneath it. Names omit the leading `Elements.`; Lean's three foundations and `sorryAx` are left out, as in an entry's `axioms`. Each list is sorted by string. Each entry's own `proved_rules` (below) names those it rests on. |
| `shared_step_axioms` | object, name to list of names | **New** (16 November 2026). Exactly the shared steps listed in any entry's `shared_steps`, with the axioms `collectAxioms` finds beneath each step itself, computed once per step. Names omit the leading `Elements.`; Lean's three foundations and `sorryAx` are left out, as in an entry's `axioms`. Each list is sorted by string. `v1 render` writes the certificate's table of shared steps from this object and the entries' `shared_steps`. |
| `shared_steps_through` | object, name to object | **New** (19 November 2026, rubric v2 4.6). The shared steps that no entry's `shared_steps` lists but that a listed step calls on, directly or through other such steps: each found by the walk that finds an entry's `shared_steps`, run from the step with its own name as home, and kept when it brings in an entry. Each gives `brings_in`, `file` and `line` as an entry's `shared_steps` does, and `axioms` as `shared_step_axioms` does. Each entry's own `shared_steps` is unchanged by it. `v1 render` gives each step a row of the certificate's table of shared steps. |
| `step_calls` | object, name to list of names | **New** (19 November 2026, rubric v2 4.6). For every step of `shared_step_axioms` and of `shared_steps_through`, the shared steps it calls on itself, found the same way, each list sorted by string. `v1 render` writes the table's column Through from it: the steps that call on each step. |
| `proved_rule_cites` | object, name to list of refs | **New** (23 October 2026, [#294](https://github.com/dodecaplex-co/stoicheia/issues/294)). For every theorem in `proved_rules`, with the same keys, the entries its proof cites, found by the walk that finds an entry's `cites`, as `["I.13"]` for `Tacit.inside_of_angle_add`: an entry whose proof uses a proved rule is found to cite every entry in the rule's list. Refs as an entry's `cites` writes them, each list sorted by string. `scripts/check_fidelity.py` accepts a forbidden circle rule missing from the lock as a theorem whose list holds `"III.2"`, with III.2 proved and resting on neither rule ([FORMALIZATION](../docs/FORMALIZATION.md), section 7, "Circle 2 and Circle 3"). |
| `proved_rule_foundations` | object, name to list of names | **New** (10 November 2026, [#629](https://github.com/dodecaplex-co/stoicheia/issues/629)). For every theorem in `proved_rules`, with the same keys, what `collectAxioms` finds beneath it that `proved_rules` leaves out: which of `propext`, `Classical.choice`, `Quot.sound` and `sorryAx`, each list sorted by string. |
| `construction_rules` | list of names | **New** (21 October 2026, [#150](https://github.com/dodecaplex-co/stoicheia/issues/150)). The axioms in `axiom_modules` that are [construction rules](../docs/FORMALIZATION.md#construction-rules), found from Lean's statements of them (below). Sorted by string. |

Names declared by this project omit the leading `Elements.`, as in `axiom_modules`:
`"Postulate1"`, `"Tacit.exists_centre"`, `"Magnitude.add"`. The values of
`proved_rule_foundations` use Lean's full names.
`Certificate/axioms.lock` is compared with `axiom_types` and `vocabulary` in both
directions (stage 1c).

## Each entry

The entries come in three groups: the propositions of every book, in order; then the
porisms; then the companions, each group in `prop_key` order. Read an entry by its
`ref`, not its place.

| Key | Type | Meaning |
|---|---|---|
| `ref` | string | As above. |
| `name` | string | The declaration, without `Elements.`: `"BookIII.Prop1"`, `"BookIII.Prop1.porism"`. |
| `kind` | `"proposition"`, `"porism"` or `"companion"` | **New.** What the entry is. |
| `of` | string | **New**, on porisms and companions only: the parent's ref, `"III.1"`. A proposition has no `of`. |
| `attached` | list of refs | **New**, on propositions only: its porism, then its companions, in `prop_key` order; `[]` when it has none. |
| `status` | `"proved"`, `"proved-pending"` or `"sketched"` | `"sketched"` if a `sorry` is in the declaration's own proof (through its helpers and shared steps); `"proved-pending"` if it rests on one only through what it cites; `"proved"` otherwise. A proposition, as before, also takes its porism's: it is not finished until its porism is. A companion's status is its own, and changes no other entry's. |
| `cites` | list of refs | The entries the proof uses directly. **Changed**: a use of a porism is now recorded as the porism, `"III.1 Por."`, where it was recorded as `"III.1"`, and a use of a companion by its own ref. Sorted by string, as before. A call of another entry's `where` helper, declared inside that entry, is recorded as a use of the entry (16 November 2026): `Prop46.construction`, which I.47 calls to describe its outward squares, gives I.47 `"I.46"`. Since 5 December 2026 two helpers are boundaries: `Elements.BookI.Prop1.construction` and `Elements.BookI.Prop11.construction`, which keep the statements I.1 and I.11 had until then. A call of either from outside its entry is a use of the entry and no more, as a call of the entry is: the caller cites the entry, and takes nothing else from the helper or its proof into `cites`, `direct_axioms`, `own_axioms`, `inherited` or `shared_steps`. |
| `superposition_keeps` | list of strings | `[]` in every entry since 14 November 2026, when the rule of superposition became one plain placement: it names no kept fact apart, the area it keeps is in its own statement, and an entry rests on it through `axioms`. The field remains in the published format and is always `[]`; it is no longer computed by a dependency walk. Until then it held the named facts kept by the hypothetical placement that the proof used, `"area"` for `Elements.Superposition.Kept.area`. The `mentions` walk followed the entry's proof and its helpers up to other entries; the field inherited their kept facts transitively, just as `axioms` does, and a separate full walk checked this inheritance. It recorded use of the fact, not merely the presence of `Tacit.superposition` or `kept` in a type: `Tacit.superposition` assumed the kept area whether or not a proof used it. The walk saw the name `Elements.Superposition.Kept.area`; a derivation that took the area's literal from `kept` by `Elements.Superposition.Branch.kept` would not have been seen, and only I.4 and I.8 may apply the rule at all. Length and angle were not recorded. |
| `common_notions` | list of strings | Every Common Notion beneath the proof, through what it cites too: `"C.N. 1"` and so on. A walked local declaration's value that named `Elements.Superposition.Coincidence.step`, the restricted calculus's coincidence step, recorded `"C.N. 4"` until the calculus left the edition on 14 November 2026; Facts.lean no longer looks for it, and I.4 and I.8 name `CommonNotion4` and its companions instead. |
| `axioms` | list of names | Lean's `collectAxioms` of this declaration alone, without Lean's three foundations and `sorryAx`. `Tacit.centre_unique` is now a theorem, proved in `Elements/Figure/Circles.lean` from circle intersections, equal radii (Definition I.15) and the order of lengths; where a proof rests on it, its list holds the axioms beneath it. The list follows each proof's dependencies; `tests/certificate_expectations.json` pins what III.1's and its porism's lists must hold. |
| `proved_rules` | list of names | **New** (26 October 2026, [#168](https://github.com/dodecaplex-co/stoicheia/issues/168)). Every proved rule the entry rests on: each name of the top-level `proved_rules`, a tacit rule that is a theorem now, that its statement or its proof reaches, through what it cites, its Common Notions, its shared steps and the proved rules themselves, wherever `collectAxioms` goes. A proved rule leaves only its own axioms in `axioms`, never its name, so this list is where a use of one shows. Names omit `Elements.`; sorted by string. On 26 October 2026 III.1's held 24 names and III.3's 25, the one more being `Tacit.adjacent_eq_of_right`, I.13's corollary. Four pins of `tests/certificate_expectations.json` read it, since 26 October 2026: those of III.1, III.1 Por., III.2 and II.14, each excluding all eight tacit rules that the retirement of #119 made theorems (the stronger pins #168 calls for). The pins on those entries' `axioms` that exclude the same eight can no longer fail. `scripts/negative/retired_rule_used.py` plants a use of `Tacit.centre_unique` in III.2's proof, which leaves III.2's `axioms` and `cites` as they are, and of the expectations only the pin on III.2's `proved_rules` refuses it, beside III.2's review stamp, which any edit to the file trips. |
| `direct_axioms` | list of names | The axioms the proof uses itself, through its helpers and shared steps, but not through another entry it cites or a Common Notion: exactly `own_axioms` together with the keys of `inherited`, besides any of Lean's own foundations it lists, which those two leave out, as `axioms` does. On 5 December 2026 `propext` was the one so listed, in 41 entries: the propositions I.45 to I.48, II.1 to II.8, II.11, III.14, III.24, III.26 to III.30 and III.37, and the companions `Prop45.fan`, `Prop45.fan_boundary` and `Prop45.figure` of I.45, `Prop47.sq` of I.47, `Prop48.sq` of I.48, `Prop1.general` and `Prop1.two` of II.1, `Prop14.fan`, `Prop14.figure`, `Prop14.outline`, `Prop14.outline_side` and `Prop14.square` of II.14, `Prop9.general` of III.9, `Prop18.contact_locallyEqual` and `Prop18.contact_lt` of III.18, `Prop27.of_measure` of III.27, `Prop29.of_measure` of III.29, `Prop30.halves` of III.30, and `Prop31.greater` and `Prop31.less` of III.31. The policy on superposition reads it, so a proof may not reach that rule through a lemma either. |
| `own_axioms` | list of names | **New** (18 October 2026, [#65](https://github.com/dodecaplex-co/stoicheia/issues/65)). The axioms the proof's own Lean names: in the declaration itself, in a helper written for its proposition (in the proposition's namespace: `Prop7.short`; for a porism or companion, its proposition's, as `Prop1.middle` is III.1 Por.'s), or in Lean's auxiliary declarations for them; Lean's three foundations and `sorryAx` left out, as in `axioms`. Sorted by string. III.2's has 12 at commit 95b7491. Circle 1 (`Tacit.between_of_inside_chord`), Circle 2 (`Tacit.inside_of_between`) and Circle 3 (`Tacit.outside_of_between`) are not axioms: Circle 2 has been a theorem since 19 October 2026 and Circle 3 since 24 October, and all three are now proved after III.2, in `Elements/BookIII/Prop02.lean`, from its corollary `Prop2.within`, so none occurs in any entry's `axioms`, and a proof that used any of them would cite III.2 (`proved_rule_cites`, above). |
| `inherited` | object, name to list of objects | **New** (18 October 2026, #65). The rest of `direct_axioms`, Lean's foundations aside: each axiom the proof's own Lean does not name but reaches through a lemma it calls, of Book Zero (`Elements/Figure/`) or a shared step (`Prop30.meet`, or another proposition's helper, as `Prop1.perpendicular` is for III.19), with each such lemma: `name`, `file`, `line`, as in `shared_steps`, sorted by name. An axiom the proof's own Lean names is in `own_axioms` alone, even when a lemma brings it in too. An excerpt from I.5's entry is `"Postulate3": [{"name": "exists_between_nearer", "file": "Elements/Figure/Circles.lean", …}]`: its own Lean draws no circle, and the lemma that keeps a point taken at random near enough does. A proposition it cites may bring the same axiom in as well, as I.3 brings Postulate 3 into I.5. |
| `lean_foundations` | list of names | Which of `propext`, `Classical.choice` and `Quot.sound` it rests on. |
| `shared_steps` | list of objects | The project's own lemmas outside the declaration's namespace that bring in at least one proposition: `name`, `brings_in` (refs), `file`, `line`. For a porism or companion, the parent's own helpers (`Prop1.middle`) count as its own, not as shared steps. A proved rule that the proof's own Lean calls is listed when it brings in a proposition, as Circle 1, Circle 2, Circle 3 and Intersection 2 bring in III.2 (Circle 1, `Tacit.between_of_inside_chord`, is listed, as in III.7's entry), and `tests/certificate_expectations.json` pins that no entry lists Circle 2, Circle 3 or Intersection 2 (#429). Such a rule called only through another shared step is not listed: that step is, for what it brings in includes what the rule does. |
| `enunciation` | string | The declaration's docstring. For a proposition it is Heath's enunciation (check_fidelity insists on it); for a porism, our docstring, which quotes Heath's porism; for a companion, our docstring saying what it adds. |
| `statement` | string | **New.** The declaration's type, printed as below. Review records are fingerprinted from it (`heath.review_fingerprint`). |
| `cited_laws` | list of objects | **Removed**: `Certificate/Facts.lean` no longer writes it. Added on 21 October 2026 (#150), it was only on an entry whose own declarations, as `own_axioms` reads them, named a law of `Elements.Superposition.Cited`: I.4 and I.8 until 14 November 2026, and none since, when the restricted calculus and its laws left the edition. One object for each law they named, in the order of the `Cited` type: `law`, the constructor's name (`"lenSymm"`); `proofs`, the theorems that proved it, each stating exactly `Cited.Holds primitives` of that law (below): `name`, `file`, `line`, as in `shared_steps`, sorted by name; and `construction_rules`, every [construction rule](../docs/FORMALIZATION.md#construction-rules) that `collectAxioms` found beneath any proof of that law the entry reached (below), sorted by string. The laws were read from the constants the entry's own Lean named, not through `Derives.map`. A law named with no proof reached failed the run, since an empty list would read as a law proved with no construction rule. |

Every walk of a proof reads a declaration through `mentions`, and these walks give `cites`,
`direct_axioms`, `own_axioms`, `inherited`, `common_notions`, `shared_steps` and
`proved_rules`: `mentions` reads each declaration's type and value, opaque values
included, and an inductive type's constructors. For
`common_notions`, each local declaration visited was also checked for
`Elements.Superposition.Coincidence.step` named in its value (none could name it after the
restricted calculus left the edition on 14 November 2026, and Facts.lean no longer makes
the check: it counts only the Common Notions it lists). Like `#print axioms`, the check
recorded what the proof term named, through the local declarations it named, without
evaluating it. Each of `Derives.len_congr`, `Derives.angle_congr` and `Derives.area_congr`
took a first explicit argument of type `Coincidence`. A derivation taking the step
supplied `Coincidence.step` (`.step` and `⟨⟩` elaborated to that constant too). A transformer
such as `Derives.map` or `Derives.sound` that only passed a derivation's own marker along
as a bound variable added no step. If a helper itself named the constant, it counted even
when evaluation would not take that branch. Merely reaching an inductive type's constructor
list counted neither its congruence constructors nor the marker. No transformer was skipped.

Every walk checks the declaring module of each constant it reaches, before stopping at
an entry, axiom, Common Notion or shared step. A declaration in `Elements` or a module
below it is local, as is a declaration in the emitter itself. Only declarations from
Lean's own modules may be treated as external leaves: modules under the roots `Init`,
`Std` and `Lean` whose `.olean`, as Lean's search path finds it for the import, lies in
the library directory of the running `lean`, both paths resolved. These are exactly the
roots, besides `Elements`, imported by the environment that Facts.lean loads with Lean
4.35. Any other reached module fails the certificate before it writes `facts.json`, with
a message naming the declaration and its module. The module comes from Lean's
environment, regardless of the declaration's namespace: a helper named
`Elements.Hidden.step` in `Staging.Hidden` is refused. Nor is a module's root evidence
of its origin: a separately compiled `Lean.Hidden` is refused too. This applies to
dependencies in types as well as values, and to the vocabulary walk. An imported helper
that no walk reaches does not fail the certificate.

`own_axioms` comes from the walk that gives `direct_axioms`, stopped at each lemma
the proof's own declarations call, as the walk for `shared_steps` is; what a lemma brings
in is found by the walk for `direct_axioms`, started from the lemma. Facts.lean checks
itself against Lean: each entry's `axioms` are exactly its `direct_axioms`, the axioms of
its Common Notions and the `axioms` of every entry in `cites`; and its `direct_axioms`,
Lean's foundations aside, are exactly its `own_axioms` and the keys of its `inherited`.
So its `axioms` are its own, those it inherits, its Common Notions' and those of what it
cites. `proved_rules` comes from a walk of its own, `beneath`, which reads through
`mentions` as the others do and goes wherever `collectAxioms` goes: through the entries
cited, the Common Notions, the shared steps and the proved rules, recording each axiom
and each proved rule it meets. Facts.lean checks that this walk finds exactly the
entry's `axioms`, so its proved rules are those of the walk that finds them. The Common
Notions named as theorems count even though `collectAxioms` cannot see them, and some
rest on tacit rules (C.N. 3 and C.N. 5 use `Tacit.add_lt_add_right`). The restricted
calculus's marked coincidence steps counted as C.N. 4 while it stood; equality substitution
justified them, as it does the three `CommonNotion4` theorems. The marker added no axiom and
changed no axiom field.

`construction_rules` reads statements, not proofs. For each axiom in `axiom_modules` it
takes the statement's conclusion and reads it as the definition of a construction rule
says, with its polarities: a definition of this project at the head of a term is unfolded
there, a `let` there is substituted into its body, and a projection of a structure that a
definition of this project gives (the `≤` of an instance, inherited through another
structure or not) is read through that definition. Everything else is a leaf that asserts
no existence: an opaque word, an axiom, a theorem, a constructor, a `match` or recursor
that is not reduced, Lean's own definitions, and every structure or inductive type but the
connectives the polarities read (`And`, `Or`, `Iff`, `Exists`), of this project or Lean's,
which is read as a word and never unfolded: its fields and constructors are not read.
That is why `Tacit.superposition`, while its statement was the structure
`Superposition.Rule`, was not a construction rule: the rule's one field assumes a triangle,
and `Triangle`, the negation of `Collinear`'s `∃`, assumed would put that `∃` in positive
position if the structure were unfolded. Stated plainly from 14 November 2026, it concluded
that the corner laid down exists, and was one. An elimination rule since 15 November 2026,
it concludes an equality of two magnitudes, and is not one. A statement read deeper than 1000 steps, an
unfolding counting as one, fails the run instead of being followed.

`cited_laws`, while Facts.lean wrote it, walked twice. The walk for `own_axioms` gave the entry's own declarations,
whose `mentions` named the laws, and the lemmas they called on. A second walk from the entry,
through every declaration of this project and stopping at the other entries, found every
proof of each law that the entry reached. `proofs` listed the proofs the entry's own Lean
named directly, among its own declarations and the lemmas they called on, when there were any
and every proof reached lay beneath one of them; otherwise (when the entry's own Lean
named only a theorem that proved a list of laws, say) it listed every proof reached. Either
way the proofs listed had every proof reached beneath them, and `construction_rules` was
what `collectAxioms` found beneath every proof reached: the run checked that the proofs
listed had exactly those construction rules beneath them, and failed if they ever differed.
The field read theorems, not the term that discharged a law. A law discharged in place, by
a term that was not such a theorem, while such a theorem was reached elsewhere, would have been shown
with that theorem's proofs and rules, not the term's. Each law I.4 and I.8 cited was
discharged by a theorem of its own.

## Printing a statement

`statement`, `axiom_types` and the types and values in `vocabulary` are printed by
`ppExpr` with these options, so that every name is written out and nothing hides behind
notation:

```lean
pp.notation false
pp.fullNames true
pp.funBinderTypes true
pp.fieldNotation false
pp.structureInstances false
format.width 100000
```

and then every run of whitespace is made one space, and the ends trimmed: one line each.

At commit d040117 this gives, for III.1's porism,

```text
∀ {A B C D G : Elements.Point} {ABC : Elements.Circle}, Elements.Centre G ABC → Elements.OnCircle A ABC → Elements.OnCircle B ABC → Elements.Between A D B → Eq (Elements.len A D) (Elements.len D B) → Not (Elements.Collinear A B C) → Eq (Elements.ang A D C) Elements.rightAngle → Elements.Collinear D C G
```

and for `axiom_types["Postulate1"]`,

```text
∀ (A B : Elements.Point), Ne A B → Exists fun (L : Elements.Line) => And (Elements.OnLine A L) (Elements.OnLine B L)
```

`heath.fingerprint` of III.16's statement followed by III.16 Por.'s is
`sha256:9fd59073303dbcdc`, and of I.40's `sha256:5ea666d96871b7f8`; an implementation
can be checked against these.

## The vocabulary

Start from the statements of the axioms in `axiom_modules` and the `statement` of every
entry: the propositions, the porisms and the companions. Take every constant they
mention; for each word found, every constant in its type; for a definition or instance,
also every constant in its value; and for an inductive type or structure, its
constructors; and go on until nothing new appears. Keep what this project declares, apart
from the axioms themselves (they are in `axiom_types`). Stop at Lean's own constants
(`Eq`, `Exists`, `HAdd.hAdd`), fixed by the toolchain, under `Init`, `Std` and `Lean`.
Refuse a reached declaration from any other module outside `Elements`, as above.

So the vocabulary holds the words the assumptions are stated in and the words the claims
are stated in. A word that only the entries' statements use, as `Touches`,
`EqualCircles`, `circumference`, `rect` or `Parallel`, appears in them by name alone, so a
change to what it means would leave the printed statements, and every review
fingerprint, as they were. The lock catches it instead: `Certificate/axioms.lock` holds
every word, and a changed word fails `check_fidelity.py` until the change is a decision.

Each value is `"<kind> : <type>"`, with `" := <value>"` after it for a `def` or
`instance`. The kinds are `def` (abbreviations and noncomputable definitions included),
`instance`, `theorem`, `opaque`, `inductive`, `structure`, `constructor` and `recursor`. An opaque's
value is not printed: that Lean cannot see it is the point. An inductive type's or a
structure's constructors are entries of their own.

At commit d040117 there were 37, all reached from the axioms; with the entries'
statements, from 17 October 2026, there are <!-- count:vocabulary -->150<!-- /count -->. Among them:

```text
"Collinear": "def : Elements.Point → Elements.Point → Elements.Point → Prop := fun (A B C : Elements.Point) => Exists fun (L : Elements.Line) => And (Elements.OnLine A L) (And (Elements.OnLine B L) (Elements.OnLine C L))"
"Kind.angle": "constructor : Elements.Kind"
"Magnitude": "def : Elements.Kind → Type := fun (k : Elements.Kind) => NonemptyType.type (Elements.MagnitudeImpl k)"
"Point": "opaque : Type"
"instAddMagnitude": "instance : {k : Elements.Kind} → Add (Elements.Magnitude k) := fun {k : Elements.Kind} => Add.mk Elements.Magnitude.add"
"sq": "def : Elements.Point → Elements.Point → Elements.Area := fun (A B : Elements.Point) => Elements.rect A B A B"
```

The instances matter even though the printed statements do not show them: `a + b` in an
axiom is `HAdd.hAdd a b`, and which addition it is lives in `instAddMagnitude`.

## What reads it

In this public Book I cut:

- `v1 prove`: checks `axiom_modules`, `axiom_types`, and `vocabulary` from `facts.json`
  against [`Certificate/axioms.lock`](axioms.lock), alongside [`Certificate/ReleaseI.lean`](ReleaseI.lean),
  a full environment `sorryAx`/axiom audit across `Elements` and `Audit`, and `leanchecker --fresh Elements`.
- `v1 reads`: uses `propositions` (`shared_steps`, `inherited`, `cites`) from `facts.json`
  to compute each Book I unit's exact dependency read set.
- `v1 render`: the pages, CERTIFICATE.md and GRAPH.md. A page's table splits
  what the proof uses itself by `own_axioms` and `inherited`, and its list of tacit
  rules marks each, with the lemmas an inherited rule comes in through; CERTIFICATE.md
  counts both.

In the private development repository (not shipped in this public cut):

- `scripts/check_fidelity.py`: the policies, for every entry; that the porism entries are
  exactly Heath's porisms; that every attached entry of a complete book is proved; the
  axiom lock; the review stamps; and the facts pinned in
  `tests/certificate_expectations.json`, among them the
  top-level `construction_rules`, every entry's `shared_steps`, read by each step's
  `name`, and the `proved_rules` of III.1, III.1 Por., III.2 and II.14.
- `scripts/render.py`: `book/names.md` ([FORMALIZATION](../docs/FORMALIZATION.md), section 2).
  Until 14 November 2026, on I.4's and I.8's pages, a table gave each law of
  `cited_laws`, its proofs, linked where Lean declared them, and the construction rules
  beneath them.
- `scripts/review_stamp.py` and `heath.review_fingerprint`: the review records' stamps.
