# Review records

Each Book I proposition has a review record, `review/I/NN.toml` (for example,
`review/I/40.toml`). It says what the fidelity check cannot. The check makes sure the
Lean quotes Heath word for word; the record says whether the Lean statement means what
Euclid's enunciation means, and how each passage of his argument appears in the Lean.
The page shows it under the enunciation, before the reader meets the green check.

A record carries binding hashes: of the statements (`fingerprint`), of
the Lean file (`lean`) and of the record's own text (`text`), and in Book I also of the commentary,
figures and further reading (`page`), of the shared lemmas the proofs use (`lemmas`) and of the verdict fields
(`verdict`), as "Stamps" below says. Binding alone establishes no reading:
`v1 restamp` leaves the reading fields unchanged, and `unread` marks binding stamps
with no reading behind them. When any of these hashes changes, the corresponding
stamp is stale. The record's tags come from [terms.toml](terms.toml). In this public
Book I cut, [`v1`](../v1/README.md) checks Book I
proofs, fidelity, links, unit ownership, unit read sets (with files the private development repository keeps) and the records' schema and stamps; the Python tooling referenced
below (`scripts/heath.py`, `scripts/review_stamp.py`, `scripts/check_fidelity.py`,
`scripts/sweep_citations.py`, `scripts/check_acceptance.py`, `scripts/render.py`,
`scripts/check_style.py`) and development guides (`docs/WORKFLOW.md`, `docs/STYLE.md`,
`docs/ACCEPTANCE.md`, `docs/provenance/`) live in the private development repository and are
not shipped in this public cut.

Where to begin: with Heath's enunciation and the Lean statement, each read on its own,
before any commentary about how they agree. "None" is a perfectly good answer for an
exception, and most records are short.

## Two stages

- **`exceptions`** (brief 0005, stage 1). Every departure is declared: the statement's
  scope, the route, the representation, an overlap with an axiom, and every passage that
  the Lean does not plainly carry beneath it. Each run of `--` lines with no Lean under
  it must be declared as a passage, and a `/- … -/` remark ends a run: a remark may stand
  above a run's first sentence, between its last sentence and its Lean, or under the Lean,
  while one between two sentences that share one step of Lean leaves the first with none,
  so move the remark or declare that sentence (III.16 declares "But DA is equal to DH").
- **`full`** (stage 5). Every substantive passage is classified as well.

## The sections

`[statement]`, `[route]` and `[review]` are required; the others appear only when they
have something to say. Unknown sections and keys are faults, so a misspelling is caught.

### `[statement]`: what the theorem proves

| Key | Type | Required | Meaning |
|---|---|---|---|
| `scope` | `"full"`, `"restricted"` or `"partial"` | yes | How much of the enunciation the theorem proves, with the companions listed below. |
| `hypotheses` | list of strings | when restricted | Each extra hypothesis that excludes a case Euclid's words admit, in words, as `docs/STYLE.md`, section 1, "Hypotheses in words", says. |
| `omitted` | list of strings | when partial | Each clause with no formal conclusion, quoted exactly from Heath's enunciation or porism. |
| `note` | string, one line, at most 160 characters | unless full | What the theorem proves, in plain words, shown in the page's field table. |
| `short` | string, one line, at most 70 characters, no full stop | unless full | The same in a few words, shown beside the badge: "bases that meet end to end". It follows a colon or a bracket, so it begins with a small letter. |
| `fingerprint` | `"sha256:"` and 16 hex digits | stamp | The statements this record reviewed (below). |
| `companions` | list of references | no | Companion theorems counted in the scope, as `"I.40 join"`. |
| `by_companion` | list of Lean names | no | For a `full` scope whose main theorem alone is narrower than the enunciation: the companions that carry the rest, as `"Prop14.outline"`, each one listed in `companions`. The page's headline, the certificate's Statement column and the book's summary then say "with its companions" ("whole, with companions") and name them. |
| `reading` | string, one clause on one line, at most 120 characters, no full stop | no | For a `full` statement that takes one reading of Euclid's setting-out, where the words leave the shape of the figure to an inference: the reading, in a clause that follows "for", saying what the proof covers and what it leaves out, as I.43's "the figure Euclid sets out, the complements meeting at one point K of the diagonal; Proclus's further cases left out" did until its companions proved those cases (19 November 2026). It needs a `note`, which says the same on the page's Statement row in place of "The whole enunciation.". The page's headline says the proof is "for" the reading, in place of "as Euclid states it", and its Departures line names it; the book's headline, the certificate and the README name it too. The scope stays `full`. |

- **full**: every clause of the enunciation, and of the porism if there is one, for every
  configuration Euclid's words admit, in the meaning the representation gives them. A
  statement that leaves out one of Euclid's hypotheses, and so claims more, is still
  full (tag it `hypothesis-dropped`). So is a statement that takes one placing of the
  figure, when a proved equality carries it to every other: so was I.47's, its squares
  standing outward, as Euclid describes them, before `Prop47` itself carried the result to
  squares on either side, squares on one straight line being equal whichever side they
  stand on (`Prop46.square_eq`). Cases a commentator adds beyond Euclid's words are
  commentary, not scope; Proclus's for I.43 lie within them, and `Prop43` states them, its
  companions `Prop43.apart` and `Prop43.overlap` proving them.
- **restricted**: every clause is proved, but only under extra hypotheses that exclude
  configurations Euclid's words admit. `hypotheses` lists them. Hypotheses that only name
  what his words already presuppose, as that a triangle's corners are not on one
  straight line, are not listed.
- **partial**: some clause has no formal conclusion. `omitted` quotes it, and the record
  needs a `[coverage]` clause map. A partial statement may have extra hypotheses too.

Items about the porism begin "Porism:". When `companions` are listed, `scope` describes
the main theorem together with them, and the note says which declaration covers what.

The **fingerprint** is `heath.review_fingerprint(facts, ref)`: a hash of the `statement`
that facts.json prints for the theorem, followed by those of everything attached to it,
its porism and then its companions ([Certificate/FIELDS.md](../Certificate/FIELDS.md)).
If it no longer matches, a statement changed after the review.

### `[route]`: whose argument the Lean follows

| Key | Type | Required | Meaning |
|---|---|---|---|
| `kind` | `"euclid"`, `"modified"` or `"alternative"` | yes | See below. |
| `note` | string | unless euclid | How the route differs from Euclid's: each departure, named once. A step the Lean takes by Euclid's own reason, and a fact he reads off his figure without writing it, are declared as passages where a helper does the step or supplies the fact under one of his sentences, not here (the incidences that Book Zero supplies throughout need no passage of their own: see `euclid`, below); so is the diameter by which our notation measures a four-sided figure (`quadArea`) where the Lean only cuts the figure into the parts he reads off it, or adds them (I.35's whole parallelograms, the sums of I.45 and I.47), and so is the division by which it measures a rectilineal figure given by its outline (`Outline.area`): that every division of the outline into triangles gives one sum (`Figures.area_eq`) is the notation's. But where the Lean measures a parallelogram by its other diameter to carry a proposition's conclusion to the figure his sentence names, that a parallelogram is one area whichever diameter measures it (`Parallelogram.quadArea_rotate`: the diameters cross, and the four triangles about the crossing make it up either way) is an argument over areas that Euclid does not make. A record that names it does so here, under his sentence, as I.36's, I.37's, I.38's, I.45's and I.47's notes do; a passage of another kind than `different` that explains it discloses it and does not name it. |
| `length_reason` | string | no | Why the proof may be longer than the bound on its length (eight lines of Lean, its own lemmas included, for each of Euclid's lines), in plain words. A record that gives one names a departure, so its route is not `euclid`. |

After the `[route]` keys, one `[[route.citation_departures]]` table for each citation departure: a place where,
under one of Euclid's sentences, the Lean cites a proposition, postulate or definition that Heath does not cite there,
or leaves out one that he does. These tables describe the proof as written. The route note explains each
difference; the table lists it. They do not assert that every proof of the same statement must differ there.

| Key | Type | Required | Meaning |
|---|---|---|---|
| `keys` | list of strings | yes | The citation check's names for the departure: `"extra:<anchor>:<name>"` for a citation Heath does not print under one of Euclid's sentences of the proof, `"missing:<anchor>:<name>"` for one he prints that the Lean leaves out; `<anchor>` names the sentence by the first twelve hex digits of the SHA-256 of its words, normalised as the quotation check normalises them. Each key is listed once in the record, and every key must still be one the check finds. |
| `reason` | string | yes | Why the Lean departs there, in plain words, as the route note says it. |
| `passage` | string | no | The `at` of a passage of kind `different` that names the same step, so that the two are one departure. |

```toml
[[route.citation_departures]]
keys = ["extra:a4c327a8f5d5:Prop30"]
reason = "The Lean proves by I.30 that the parallel AF meets CD at F. Euclid reads the meeting off his figure, and Heath gives no reference to I.30 here."
```

A record that lists a citation departure has a `modified` route.

- **euclid**: the Lean follows Euclid's argument. Helpers, groupings and facts he reads
  off his figure without writing them (a point between two others or off a line, two
  points distinct, a triangle that exists) do not change the route. Nor does a case that
  the Lean takes in his own argument, or that lies beyond his statement, which the Lean
  takes as well: it is declared as a passage (`case`, `helper` or `given`). A helper that
  does a step under one of his sentences is declared as a passage too, with the fact of
  his figure it supplies, and so is a grouping. The incidences that Book Zero
  (`Elements/Figure/`) supplies throughout (two points distinct, a point off a line,
  three points that make a triangle) need no passage of their own: a passage names one
  only where it belongs to a step under one of his sentences (as I.6's, for the two
  conclusions of I.4, names the triangle DBC that I.4 needs, or I.15's, for the crossing
  lines, names the triangles that let AE stand on CD and DE on AB). A case within his
  statement that his proof does not reach, and
  that the Lean proves by an argument not his, does change the route, however small the
  case is (the rubric, item 2.1): the route is `modified`. So does a fact he writes as a
  sentence of his proof, with a reason or with none, when the Lean reaches it by a
  proposition he does not cite there or by an argument he does not make, however short:
  I.28's "and they are alternate", which he reads off his figure and the Lean proves by
  Pasch 3, is such a step, named under `[route]`. The part less than the whole is not:
  where he reads the part off his figure, his reason is Common Notion 5, however the
  Lean adds the parts (`area_lt_of_cut`, `onRay_of_angle_eq`, `angle_lt_of_between_left`,
  as in I.6, I.14, I.18 and I.26), and the step is declared as a passage.
- **modified**: Euclid's argument, with a step done materially differently: another
  construction, or one of his steps, or a case within his statement that his proof does
  not reach, argued another way, small or not (I.2, where A is B itself, which "let the
  straight line AB be joined" does not reach; III.27, whose reductio, where the angles at
  the circumference are obtuse, runs on the angles standing on the circumferences that
  remain).
- **alternative**: a different proof altogether, labelled as one on the page. No route of
  Books I to III may be one (ACCEPTANCE, P3): an alternative proof
  is kept there as a companion beside Euclid's route, as III.24's proof by the radii is
  (`Prop24.equalCircles`, beside the main theorem `Prop24`).

### `[representation]`: how Euclid's objects are put into Lean

| Key | Type | Required | Meaning |
|---|---|---|---|
| `tags` | list of tags from [terms.toml](terms.toml) | yes | Every term that applies, scope tags included. |
| `note` | string | no | What the representation means for this proposition. |

A tag of kind `scope` may appear only when the statement is restricted or partial.

### `[overlap]`: a rule that contains the proposition, or supplies a step of a proof of it

| Key | Type | Required | Meaning |
|---|---|---|---|
| `rule` | string | yes | The axiom, named as facts.json names it: `"Tacit.exists_centre"`. |
| `also` | list of strings | no | Any further axioms that contain the proposition, or supply its step, only together with `rule`, as III.6's record listed `"Tacit.centre_inside"` until that rule became a theorem. |
| `kind` | `"states"`, `"gives"`, `"step"` or `"equivalent"` | yes | The kind of the proposition's row in the catalogue (below). |
| `note` | string | for `step` | What follows for the page: the proof reconstructs Euclid's reasoning within our foundations, and does not establish the rule. For a step, which step the rule carries, and in which proof. |
| `row_digest` | `"sha256:"` and 16 hex digits | yes | The catalogue row the table binds: the SHA-256 of the row's cells, each trimmed with its runs of spaces made one, joined by `\|`. A change to the row makes the record stale until it is bound again. |

A record has one `[[overlap]]` table for each row of the catalogue that names its proposition (I.4 and I.8 each
bind two: their own row, and the row of the two together); a record with a single row may keep the one `[overlap]`
table.

The catalogue of overlaps, with their audit lemmas, is
[docs/reports/overlaps.md](../docs/reports/overlaps.md). Each of its rows is one of four
kinds, and `kind` names the row's kind in the catalogue's words:

- **states**: the rule, read for the proposition's figure, is its statement, or says more
  (historically, III.2 and Circle 2, before that rule became a theorem).
- **gives**: the proposition follows from the rule at once, in a short proof from at most
  three rules that cites no proposition, any other rules only drawing or naming the figure
  (historically, III.5 and III.6 from Diagram-segment 2 with Generalities 3 and 4,
  before that axiom was deleted on 14 November 2026; and III.2 from Circle 3, before
  that rule became a theorem).
- **step**: inside some proof, the rule carries a step that is the proposition's content,
  or a case of it, and does not give the proposition at once (as for I.13, a consequence of
  which, Metric 5's upper bound, carried a step of I.47's proof until 28 October 2026).
- **equivalent**: over the other axioms, the rule is exactly as strong as the propositions
  of the row together: the rule proves them, and they together prove the rule (the rule of
  superposition, with I.4 and I.8).

The page words its overlap by the kind, in the line under the enunciation and in the
book's summary, which also heads the book's index, its section of CERTIFICATE.md and its
row of README.md. A rule that states the proposition or gives it at once "contains" it;
a rule that supplies a step "supplies a step of a proof of it" ("supplies steps", as in
I.4, where it supplies more than one), and is never said to contain it. Each says too
whether our proof rests on all, some or none of the named rules, from facts.json's
`axioms`; when it uses some but not all, each rule used and
each unused is named. The table's Overlap row names the rules and gives the record's
`note` word for word (with no note, it says by the kind that the rules contain the
proposition, or supply a step of a proof of it); it adds the account of which rules our
proof rests on only when the proof uses some but not all. Every `[overlap]` names its
kind, and one that does not is a fault, so no page words an overlap by a guess.

### `[coverage]`: the clause map

Required when the statement is partial, and shown before the Lean.

| Key | Type | Meaning |
|---|---|---|
| `checked` | list of strings | The claims the Lean proves, in plain words. |
| `explains` | list of strings | Results the Lean proves that carry Euclid's argument for the clauses it leaves out. |
| `text_only` | list of strings | The claims kept only in Heath's text and the commentary, each quoted exactly from Heath. |

### `[[passage]]`: how a passage of the proof appears in the Lean

One table for each passage declared, in the order of the proof.

| Key | Type | Required | Meaning |
|---|---|---|---|
| `at` | string | yes | The passage's first words, quoted exactly from Heath's proof, enough of them to occur there once. For a run of `--` lines with no Lean beneath it, the run's first words. |
| `kind` | see below | yes | How the Lean carries the passage. |
| `helper` | a Lean name | for `helper` | The declaration that does the work, as the proof calls it there, in the Lean beneath the passage's sentence: `"Prop1.middle"`; not a lemma that it calls in turn, which the note may name. If the proof calls it beneath another sentence, the note says where, as under "…" with that sentence's words. In a carried passage, the proposition's porism or one of its companions, proved on its own, written in one of three ways: `"Prop16.porism"`, `"BookIII.Prop16.porism"` or `"Elements.BookIII.Prop16.porism"`. |
| `note` | string | unless carried | One or two plain sentences, shown on the page under "How the Lean follows the text". |
| `unused` | list of names | no | The bindings this passage declares as standing for Euclid's words and not used again, each as the proof writes it: `"hAB_FC"`, `"hDC_AB"`, or `"this"` for a `have` that gives no name. For the citation sweep and reviewers; the page does not show it. |

- **carried**: the Lean beneath carries out the inference or construction. Declared only
  where that needs saying, as for a step proved as its own theorem, which the passage
  names as its `helper`: the proposition's porism, or one of its companions. Nothing else
  is carried this way: a lemma or another proposition that does a step makes a `helper`
  passage.
- **helper**: a lemma, or a rule we assume, supplies a step Euclid takes for granted; the
  note says which step.
- **grouped**: several sentences carried by one argument, or a "similarly" by one lemma.
- **case**: a case Euclid's figure leaves aside, or leaves to the reader, which the Lean
  takes as well, in the same argument or in a step of its own (II.14's ED the greater,
  III.11's A on GF produced beyond F, which Heath says Euclid would have left to the
  reader); the note says how. When the case lies within his statement and the step is not
  his, the route is `modified` as well (`[route]`, above).
- **given**: what the passage does is already given, by the statement or by how our
  objects are put into Lean, so no Lean is needed beneath it (I.16's D, which comes
  with the statement); the note says what gives it.
- **different**: the Lean argues this passage another way; the note says how. A
  passage argued another way changes Euclid's route, so its record's route is
  `modified` or `alternative`, never `euclid`.
- **unformalized**: the passage has no formal counterpart; the note says why.

The page lists the passages under "How the Lean follows the text", each led by a plain
word for its kind: "Done by `Prop6.less`", "Carried together", "A further case",
"Already given", "Argued another way", "Left in Euclid's words", "Carried",
"Drawn for the eye", or, for a porism or a companion proved on its own, "Proved
separately, as `Prop16.porism`". The sentence above
the list names such a step by the kind of theorem that proves it: "where a porism is
proved as a theorem of its own", or "where a companion is proved as a theorem of its
own", or, for several, "where a porism and two companions are proved as theorems of their
own". It counts theorems, not passages: a companion that carries two passages is one
companion.

### `[[idle]]` and `eye`: a construction drawn for the eye

One table for each sentence of Euclid's whose join or production does no work in the
proof: the Lean does not call Postulate 1 or Postulate 2 there, and a `/- … -/` remark
beneath the sentence says so. `eye`, a list at the top
of the record, names what each call would have drawn: the words after "for " in each of
`calls`, in order, as `eye = ["CA", "CB"]` or `eye = ["AD produced beyond A"]`.

| Key | Type | Required | Meaning |
|---|---|---|---|
| `at` | string | yes | The sentence's first words, quoted exactly from Heath's proof, as for a passage. |
| `calls` | list of strings | yes | Each call, as `"Postulate 1 for CA"` or `"Postulate 2 for BE produced"`. |
| `uncarried` | boolean | no | `true` when the run of `--` lines the sentence stands in has no Lean beneath it before the next run, as where the remark on the join is all that follows the sentence. The idle step then declares that run, as a passage would, and no passage need stand at the sentence only to declare it. `true`, or left out. |

The page marks each such sentence, in the list under "How the Lean follows the text", in
one form the renderer writes: "**Drawn for the eye.** "…" The Lean leaves out Postulate 1
for CA and Postulate 1 for CB here: they do no work in the proof." There is no other note,
so every page says it in the same words. A carried passage with no note, only holding
`unused` for the same sentence, is not listed beside it. The view validator,
`validateRecord` in `v1/V1/Views/Inputs.lean`, checks that `eye` matches what each idle
call would have drawn (the second element of `splitOn " for "` for each entry of `calls`),
in order. The older Python loader rejects `idle` and `eye`; its fidelity check has
no idle-step exception for runs without Lean.

`eye` and the idle step disclose a join or production that Euclid writes and the Lean leaves
out; they do not name it as a departure. A record that names it does so under `[route]`: the
route is `modified`, and its note names the step under his sentence, as I.22's and
I.45's do ("the Lean joins no DB and leaves out Postulate 1 (`Postulate1`) there").

Declare every run of `--` lines with no Lean beneath it by a passage that begins on one of
its lines, or by an idle step with `uncarried = true` that does. For example, in I.22,
where "and let KF, KG be joined;" is followed by the remark that
the Lean joins neither KF nor KG and then by the next sentence:

```toml
[[idle]]
at = "and let KF, KG be joined"
calls = ["Postulate 1 for KF", "Postulate 1 for KG"]
uncarried = true
```

`unused` is for `scripts/sweep_citations.py`, which lists every binding of a proof that
nothing uses ([FORMALIZATION](../docs/FORMALIZATION.md), section 5). Where a sentence of
Euclid's stands over one, as over I.16's equal bases, the passage whose `at` begins a
sentence of that run of `--` lines declares it by name, and nothing else does: not a note,
nor a `#` comment. `unused` is a key, which the records' `text` stamp covers
([#77](https://github.com/dodecaplex-co/stoicheia/issues/77)); TOML does not read a
comment, so that stamp never sees one change. `heath.load_review` checks that
`unused` lists distinct names, each one Lean identifier; `scripts/check_fidelity.py`,
that the Lean beneath the run binds each, so a declaration cannot outlive its binding.
The page does not show the key, but it does show the passage: one added only to hold
`unused` is listed under "How the Lean follows the text", led by "Carried", as every
passage is.

```toml
[[passage]]
at = "Therefore the base AB is equal to the base FC"
kind = "carried"
note = "The Lean proves that the base AB equals FC here, as Euclid states it; no later step uses it."
unused = ["hAB_FC"]
```

### `[figure]`

| Key | Type | Required | Meaning |
|---|---|---|---|
| `case` | string | no | The case the figure shows, when the theorem covers several, or, with `every_case` or `some_cases`, the cases it draws. The caption names it. |
| `every_case` | boolean | no | True when the figure draws every case the theorem covers, side by side or on one figure, as III.25's draws Euclid's three: the caption then reads "Drawn for every case: …" rather than "Drawn for one case: …". Needs a `case`. |
| `some_cases` | boolean | no | True when the figure draws more than one of the cases the theorem covers but not every one, as III.35's draws Euclid's two and none of Simson's: the caption then reads "Drawn for some of its cases: …" rather than "Drawn for one case: …", and the `note` says which cases the theorem covers that the figure does not draw. Needs a `case` and a `note`; not with `every_case`. |
| `note` | string | no | Where our drawing of Euclid's figure places a point otherwise than Heath's, as the Lean does, or, with `some_cases`, the cases the theorem covers that the figure does not draw; shown under the figure (docs/STYLE.md, section 7). |

The section needs a `case` or a `note`, or both, and is left out when it has neither.

### `[review]`: who read it, and what they read

| Key | Type | Required | Meaning |
|---|---|---|---|
| `stage` | `"exceptions"` or `"full"` | yes | See "Two stages". |
| `commit` | git commit, 7 to 40 hex digits | stamp | The commit recorded by the last stamp. For a re-stamp, `v1 restamp` writes the signed commit and checks it against the clean checkout's HEAD. With `--no-git` on a copy without `.git`, it writes the signed commit without checking it against history. A re-stamp records no reading. |
| `lean` | `"sha256:"` and 16 hex digits | stamp | For Book I, E10's `sha16Prefix` of the bytes of the theorem's own file: `Elements/BookI/Prop01.lean` through `Elements/BookI/Prop48.lean`, for I.1 through I.48 respectively. |
| `text` | `"sha256:"` and 16 hex digits | stamp | E10's `computeExpectedTextHash` of the record itself: what it says, without its `[review]` table and fingerprint. |
| `page` | `"sha256:"` and 16 hex digits | stamp; in Book I, yes | E10's `computeExpectedPageHash`: in this order, the proposition's commentary, `mishnah/I/NN.md`; its figures, `figures/I/NN.svg` and then the other `figures/I/NN-*.svg`, sorted by name; and its further reading, `reading/I/NN.md`; each one present taken as its name, a NUL, its bytes and a NUL ([#621](https://github.com/dodecaplex-co/stoicheia/issues/621)). Checked in this cut by `v1 chain` (control E10) and written by `v1 restamp`. |
| `lemmas` | `"sha256:"` and 16 hex digits | stamp; in Book I, yes | E10's `computeExpectedLemmasHash`: the files of the lemmas the proofs use beyond `Elements/Book<book>/PropNN.lean`: every file that facts.json names for the proposition, its porism and its companions, in `shared_steps` (the shared steps they call on) and in `inherited` (the lemmas of Book Zero or other propositions through which an axiom comes in), and the files reached by E10's declaration closure, excluding axioms and toolchain modules and stopping at other propositions or companions. Paths are sorted; each contributes its name, a NUL, its payload and a NUL. The payload is the file's bytes, except for an `Elements/` Lean file the unit does not own: `lemmaFileBytes` uses the UTF-8 bytes of the SHA-256 hex digest of its `textForm`. That form blanks comments, trims trailing whitespace and drops empty lines when lexical analysis is certain; otherwise it retains the original source (`v1/V1/BookZero.lean`). E10 applies `sha16Prefix` to the combined bytes. Checked as `page` is. |
| `verdict` | `"sha256:"` and 16 hex digits | stamp; in Book I, yes | E10's `computeExpectedVerdictHash`: every key of `[review]` but the stamps (`commit`, `lean`, `text`, `page`, `lemmas`, `verdict`), including `stage`, `author`, `reviewer`, `run`, `items`, `read`, `read_lean`, `gate`, `settled`, `unread` and `restamp`. A change to any of them after the stamp makes the record stale. Checked as `page` is. |
| `unread` | list of `"page"`, `"lemmas"` | no | Names binding stamps with no reading behind them. They bind the files as stamped but claim no reading of them. `v1 restamp` leaves this field unchanged. |
| `restamp` | string, one plain line | no | Written by `v1 restamp` when it re-stamps the records of Book I: the date and words of the owner's sign-off and the first 16 hex digits of the SHA-256 of the tree it was given for. The separate owner and ruling fields are not copied; the line guard rejects the owner's name and the forms matched by `hasRulingWord`. `verdict` binds it. It records a re-stamp of the files as they stood, not a reading: `v1 restamp` leaves the reading fields as they were. |
| `read` | git commit, 7 to 40 hex digits | no | The commit the latest reading that the provenance file names was made at, when that commit is in this repository's history. `commit` is the commit recorded by the last stamp; `read` is the commit it was read at, and the two may differ. |
| `read_lean` | `"sha256:"` and 16 hex digits | with `read` | The recorded hash of the Lean file at `read`. Equality with `lean` says that the recorded reading and current stamp identify the same proof bytes. E10 binds this field through `verdict`; it does not check the historical file. |
| `gate` | string | no | The gate reads the record stands on, as the release check binds them: for each family its score, its verdict and the cut commit it read, written from the binding's table. With `read`, the later cut. |
| `settled` | string | no | A finding of a gate read that does not clear, settled by the edition's owner, in one or two plain sentences with its ground (no ruling id). The page then says the reading was of the tree's proof and the finding was settled, and does not call it cleared. |
| `author` | string | in Book I, yes | Who wrote the proof first, by family, never a person: `"Claude (Anthropic)"` or `"OpenAI Codex"`, as the book's provenance file, `docs/provenance/<book>.toml`, names it under the proposition's key, where every later writer, by model and role, and what each wrote, are named too. |
| `reviewer` | string | yes | Who reviewed it: a person's name, or the model, as `"Claude Opus 5.5"`. From stage `full`, the model and its role, as `"Claude Opus 5.5, records crew"`, so that a reader can tell the reviewer from the proofs' authors. |
| `run` | string | from stage `full` | One plain sentence on the reading, for a reader of the record: by whom it was read and, with `read`, at which commit, with the verdict the `items` give. The account of the run itself, in words (the brief and stage, the card or ship, the reader's id, each earlier reading after a semicolon, the commit it was read at), is process detail and goes in the book's provenance file, `docs/provenance/<book>.toml`, under the proposition's key (`["I.4"]`), as `run` and `reviewer` in the words the record once held. `heath.load_review` requires a string that is not blank, and reads nothing of its form; nothing reads the provenance file. |
| `items` | table | no | Acceptance items, each `"pass"`, `"fail"` or `"n/a"`. |

`items` may be omitted or empty at either stage. `heath.load_review` checks each key's
syntax and the three verdict values, but neither requires items nor limits keys to the
acceptance checklist; `scripts/check_fidelity.py` adds no such requirement.
`scripts/check_acceptance.py` rejects other keys (P2) and fails missing verdicts (P11 to
P16). The keys and conditions for a verdict to count are in
`docs/ACCEPTANCE.md`, "Recording a review
item".

## Stamps

For Book I, `v1 restamp` writes the signed `commit` and computes `fingerprint`,
`lean`, `text`, `page`, `lemmas` and `verdict` with E10's functions. Keep each stamp
on a line of its own, `key = "value"`, as the writer requires. The `restamp` line is
not a stamp: `verdict` binds it. Re-stamping leaves the reading fields unchanged.

`text` hashes canonical JSON of the parsed record without `[review]` and
`statement.fingerprint`; TOML comments, layout and key order do not contribute.
`verdict` hashes every `[review]` key except the stamp keys named in its table row.
`page` binds the commentary, figures and further reading in the table's order.
`lemmas` binds the dependency files by the method in its row.

## What the machine checks

In this public Book I cut, `v1 prove` checks Book I proofs and locked foundations, and `v1 agree`
checks Heath wording, cited Lean names, links/anchors, and recursive Book I unit coverage;
`v1 reads` checks unit gate records against each unit's dependency read set (`v1/README.md`),
reading the unit reads, gate rubric and Heath store from the private development repository
(it cannot pass on this cut alone).
`v1 chain` checks Book I records through its controls. E10 checks stamp freshness,
and `v1 restamp` computes the hash stamps with E10's own functions. E10 does not enforce a
closed list of `[review]` keys: its verdict hash includes every non-stamp key.

The Python scripts in the development repository implement an older record contract.
`heath.load_review` rejects current Book I keys such as `lemmas`, `verdict` and
`restamp`; `scripts/review_stamp.py` has no `--bind` option. They are not validators
or stamp writers for the current Book I format. The rules below describe their
legacy checks. `heath.load_review` raises a `ReviewError` naming each fault it finds:

- the sections and keys are known, the required ones present, each of its type;
- `scope`, `route.kind`, passage `kind` and `stage` take only the values above;
  the legacy `[overlap].kind` accepts `states`, `gives` and `step`, and `step` needs a `note`;
- a restricted statement lists `hypotheses` and has no `omitted`; a partial one lists
  `omitted` and has `[coverage]`; a full one has neither; both kinds need a `note`;
- `[statement].note` is one line of at most 160 characters;
- `omitted` and `text_only` are quoted from Heath, and each passage's `at` occurs exactly
  once in his proof (whitespace aside), and no two passages share it;
- `companions` are companions of this proposition; tags are in terms.toml, with no
  scope tag on a full statement;
- a modified or alternative route has a `note`, as does every passage not carried; a
  helper passage names its `helper`; a passage argued another way (`different`) is not
  under a route of `euclid`;
- a passage's `unused` lists distinct names, each one Lean identifier, or `this`;
- a restricted or partial statement has a `short`;
- a record at stage `full` names its `run`, and its `reviewer` names a role;
- stamps have their form.

`python3 scripts/heath.py` checks the worked examples below and every record present.
`scripts/check_fidelity.py` adds what needs facts.json and the Lean files: that every
proposition has a record, that the stamps are current (if not, that its statement, its
Lean file or its record "has changed since it was reviewed"), and that every run of `--`
lines with no Lean beneath it is declared.
`scripts/render.py`, which wrote Book I's pages before `v1 render`, read a carried
passage's `helper` as the porism or a companion facts.json attached to the proposition,
and stopped, naming the proposition and the helper, on any other.

`scripts/check_style.py` reads as "Review notes" the statement's `note`, `short` and
`hypotheses`, the route, representation, overlap and passage notes, the figure's `case`
and `note`, and the clause map's `checked` and `explains`. It also reads each tag's
`meaning` and `badge` in `review/terms.toml`. S1 to S9 and S22 check their prose; S12 asks Lean
about names in backticks, except the non-declarations listed in `NOT_DECLARED`.
`docs/STYLE.md`, section 8, gives the rules and explains which findings
`REACH_PENDING` reports without failing.

## Worked examples

These two historical examples show the shape of a record. Book III's records are not
shipped in this cut; `review/I/40.toml` is. The first example is
III.16's record whole, as it stood at commit 560da15a2; the second is I.40's as it stood
at commit d040117. Their stamps serve as test values: at commit 560da15a2,
`heath.review_fingerprint` gives `sha256:bbe980064221ec4c` for III.16 (its statement, then
those of III.16 Por. and its three companions), and at d040117 it gives
`sha256:5ea666d96871b7f8` for I.40. Their `text` is `heath.text_hash` of each example as
printed here, which `python3 scripts/heath.py` checks.

At 560da15a2, III.16 was full: its three companions stated the clauses about the angle of
the semicircle and the remaining angle, and its porism was proved on its own. Its route
was modified, and its passages show five of the kinds above. The example shows the record
as it stood: its third passage calls `Tacit.line_circle_beyond` a rule we assume, and that
rule, System E's Intersections 5, has been a theorem since 14 November 2026
([FORMALIZATION](../docs/FORMALIZATION.md), section 7, "Rules now proved").

```toml
# review/III/16.toml
[statement]
scope = "full"
note = "With its companions: `Prop16.semicircle` and `Prop16.remaining` compare the two angles with every acute angle placed at A; `Prop16.acute` with any acute angle."
companions = ["III.16 semicircle", "III.16 remaining", "III.16 acute"]
fingerprint = "sha256:bbe980064221ec4c"

[route]
kind = "modified"
note = "Euclid proves the angle clauses by reductio from the second part, since a straight line would be interposed; the companions argue directly from it. The straight line of an acute angle falls within the circle, so near A the acute angle lies within the angle of the semicircle, and the remaining angle within the acute angle, each with whole small circles to spare (`Prop16.semicircle_gt`, `Prop16.horn_lt`). How near A is said by the perpendicular from A, by I.12, I.17 and I.19, which Euclid leaves unsaid."

[representation]
tags = ["mixed-angles-local"]
note = "An angle contained by a straight line and a circumference is a mixed angle (`MixedAngle`), read as the region it opens near its vertex: the angle of the semicircle is the points within the circle on E's side of AB, and the remaining angle the points without it, between AE and the circumference. A mixed angle is greater than a rectilineal angle placed at A along its straight arm, on its side, when near A the rectilineal angle lies within it with whole small circles to spare, and less the other way about. The companions place every acute rectilineal angle so, and prove that the named points give the angles Euclid draws (`MixedAngle.WellFormed`); no addition, ratio or motion of mixed angles is claimed. The centre D is given, as Euclid's setting-out names it."

[[passage]]
at = "Since DA is equal to DC"
kind = "helper"
helper = "Definition15"
note = "Euclid uses the equality of the radii DA and DC without giving a reason. The Lean obtains it from `Definition15`, Euclid's definition of a circle, which we assume as a rule."

[[passage]]
at = "But the angle DAC is right"
kind = "helper"
helper = "Tacit.adjacent_eq_of_right"
note = "Euclid takes DAC to be right, as supposed. The Lean proves this for either ray of AE beneath the setting-out, using `Tacit.adjacent_eq_of_right`, proved from I.13 and Common Notion 3, for the ray beyond A from E; Heath prints no reference to I.13 here."

[[passage]]
at = "Therefore the straight line drawn from the point A at right angles to BA will not fall within"
kind = "helper"
helper = "Tacit.line_circle_beyond"
note = "Euclid rules out a straight line entering the circle by the contradiction at C. From a supposed interior point P, the Lean obtains C on the circumference beyond P from A by `Tacit.line_circle_beyond`, the rule we assume as System E, Intersections 5, and applies the preceding contradiction."

[[passage]]
at = "Similarly we can prove that neither will it fall on the circumference"
kind = "grouped"
note = "One step shows that no point of AE but A is on the circle; it gives both \"not within\" and \"not on the circumference\"."

[[passage]]
at = "For, if possible, let another straight line be so interposed"
kind = "case"
helper = "Prop1.perpendicular"
note = "Euclid's figure keeps FA off the centre and G, the foot of DG, away from A. If FA passes through the centre, `Tacit.centre_inside` (System E, Generalities 3), proved in `Elements/Figure/RuleBase.lean`, supplies D within; otherwise I.12 draws DG and `Prop1.perpendicular`, proved using I.13, rules out G at A, since only one straight line there is at right angles to AD, with no reference to either proposition printed by Heath here."

[[passage]]
at = "and the angle DAG is less than a right angle"
kind = "helper"
helper = "BookI.Prop17"
note = "Euclid takes the angle DAG to be less than a right angle without a printed reference here. The Lean uses I.17 in triangle DGA and removes the right angle at G from the inequality by `Magnitude.lt_of_add_lt_add_left`."

[[passage]]
at = "But DA is equal to DH"
kind = "grouped"
note = "Our proof names no point H: DG, less than the radius DA, puts G within the circle by `Tacit.inside_of_len_lt` (System E, Diagram-segment 4), proved in `Elements/Figure/Incidence.lean`, which the supposed interposition forbids. One step carries both sentences."

[[passage]]
at = "Therefore another straight line cannot be interposed"
kind = "grouped"
note = "The conclusion of the second reductio, which the contradiction above has proved: the supposed FA has a point G within the circle."

[[passage]]
at = "I say further that the angle of the semicircle"
kind = "carried"
helper = "Prop16.semicircle"
note = "Proved as its own companion, III.16 semicircle."

[[passage]]
at = "and the remaining angle contained by the circumference CHA"
kind = "carried"
helper = "Prop16.remaining"
note = "For the remaining angle, `Prop16.horn_within` excludes points on AF and on its far side, which would be within the circle near A. It uses `Tacit.same_side_or` (System E, Same side 5), proved in `Elements/Figure/Incidence.lean`, to put every point of the horn on E's side of AF."

[[passage]]
at = "For, if there is any rectilineal angle greater than the angle contained"
kind = "different"
helper = "Prop16.near_inside"
note = "Euclid infers an interposed straight line from the supposed angle comparisons; the Lean instead uses `Prop16.near_inside` for containment and `near_across` for whole small circles of excess, through I.12, I.17, I.19, I.20 and III.2, for which Heath prints no references here. To put the interior point on the required ray, `Prop16.sameSideOf_of_inside` uses III.2 with `Tacit.lines_meet_of_opposite_sides` (System E, Intersection 1) and `Tacit.pasch4` (System E, Pasch 4), proved in `Elements/Figure/RuleBase.lean`; `near_across` takes a crossing of the circumference by `Tacit.line_circle_between` (System E, Intersections 4), the two intersection rules being assumed."

[[passage]]
at = "But such a straight line cannot be interposed"
kind = "different"
note = "Euclid invokes the second part to rule out the supposed interposition. The companions use it directly through `Prop16.near_inside` to find a point of the acute angle's straight line within the circle, as the route note explains."

[[passage]]
at = "therefore there will not be any acute angle contained by straight lines"
kind = "carried"
helper = "Prop16.acute"
note = "Euclid concludes for any acute rectilineal angle. `Prop16.acute` places it at A along AB and along AE by I.23, for which Heath prints no reference here, and applies the two comparisons."

[[passage]]
at = "PORISM. From this it is manifest"
kind = "carried"
helper = "Prop16.porism"
note = "Proved as its own theorem, III.16 Por., from the first part of the statement."

[figure]
case = "FA off the centre, with G distinct from A and between D and H; the mixed angles are on E's side of AB"
note = "G is drawn within the circle and H beyond G, on the circumference, as the proof finds them; Heath's figure draws the supposition, with H between D and G. CA shows the first reductio's supposed perpendicular to AB; the perpendicular in the drawn geometry is AE."

[review]
stage = "full"
commit = "e00da4b4"
reviewer = "Claude Opus 5.5, independent reader"
lean = "sha256:dd281e3d8032ec91"
run = "Read whole by Claude Opus 5.5, independent reader, at e00da4b4, with the verdicts the items give."
text = "sha256:809acb7745556361"

[review.items]
statement = "pass"
passages = "pass"
representations = "pass"
commentary = "pass"
figures = "pass"
signoff = "pass"
```

At d040117, I.40 was restricted: the theorem took the two bases end to end.

```toml
# review/I/40.toml
[statement]
scope = "restricted"
hypotheses = ["the bases BC and CE meet at C (`Between B C E`)"]
note = "Proved for equal bases that meet end to end, as BC and CE; Euclid's bases may lie anywhere on one straight line."
short = "bases that meet end to end"
fingerprint = "sha256:5ea666d96871b7f8"

[route]
kind = "euclid"

[representation]
tags = ["adjacent-bases"]

[figure]
case = "the bases BC and CE meeting at C, as in Heath's figure"

[review]
stage = "exceptions"
commit = "d040117"
lean = "sha256:5f353abf9022b4fd"
text = "sha256:39fcf9b00f4bf715"
reviewer = "Claude Opus 5.5"
```

The main theorem `Prop40` now takes equal bases anywhere on one straight line;
[I.40's current record](I/40.toml) has full scope and lists `"I.40 join"` and
`"I.40 special"` as companions. The example above remains the fixture from commit d040117.
