# Stoicheia, Book I: release notes

**Release:** `stoicheia-book-I` · Lean `v4.35.0`

<!-- summary -->
This is the release of Book I of Euclid's *Elements* in Lean 4: its 48 propositions, from the equilateral
triangle of I.1 to Pythagoras' theorem and its converse in I.47 and I.48.

## What the release contains

For each of the 48 propositions:

- **Euclid's words**, in Sir Thomas Heath's translation of 1908.
- **Two figures**: one at a glance, in the colours of Oliver Byrne's 1847 Euclid, and Heath's figure,
  redrawn; both carry Heath's letters.
- **The proof in Lean**, written to follow Euclid sentence by sentence, with his sentences as its comments.
- **A certificate** of what the proof rests on: which postulates, common notions and tacit rules, and which
  earlier propositions. Lean reports them, a Lean program in this tree (`v1 render`) writes the certificate
  from that report, and `v1 chain` writes it again and refuses the release if the two differ (controls E13
  and X03).
- **A commentary** on why Euclid's proof and ours look as they do, and further reading.
- **A review record**: what the Lean statement covers of Euclid's enunciation, whose argument the proof
  follows, and, where it departs from Euclid, each departure with its reason.

Where Book I stands:

- All 48 propositions are proved in Lean, every one as Euclid states it, or for I.40 as the text states it.
- <!-- count:routes-euclid:I -->16<!-- /count --> proofs follow Euclid's argument, <!-- count:routes-modified:I -->31<!-- /count --> follow it with one or more steps changed, and I.40's follows the argument Heath prints, with steps changed. Each page says how, and each record lists every
  departure with its reason.
- The proofs of <!-- count:p5-free:I -->29<!-- /count --> propositions do not use the parallel postulate: I.1–I.28 and I.31. The first proof that
  does is I.29's, where Euclid first calls on it. `v1 prove` fails if any proof before I.29, or I.31's, uses it.
<!-- /summary -->

The Lean of Books II and III is in the same tree, because `Elements.lean` and `Certificate/Facts.lean` import
all three books together, and Lean checks their proofs with Book I's, from the same <!-- count:axioms -->42<!-- /count --> axioms. Those books are
not part of this release: their pages, commentary and review records are not in it, and its checks of the
text judge Book I alone. Their reader's editions will be released one book at a time.

## The axiom set

Everything proved here rests on <!-- count:axioms -->42<!-- /count --> axioms: Euclid's five postulates, his Definition I.15, and <!-- count:tacit-rules:word -->thirty-six<!-- /count -->
tacit rules, what Euclid reads off his figure, or takes from the meaning of his words, without saying so.
[AXIOMS](AXIOMS.md) lists all <!-- count:axioms -->42<!-- /count -->, each in one plain sentence, with the first proposition whose proof rests on
it.

- **Side-angle-side is a theorem, and the rule beneath it constructs nothing.** Euclid proves I.4 by
  applying one triangle to another. We state that application as one tacit rule, superposition: to prove two
  magnitudes equal, a proof may act as though the one triangle had been applied to the other, its sides, its
  angles and its area kept. No point comes back from the rule. Only I.4 and I.8 may call it
  directly (checked by `v1 prove`, [`Certificate/ReleaseI.lean`](Certificate/ReleaseI.lean), condition L4, and in the release chain by control A-28); later proofs can rest on it through them. Beside the
  other axioms it is exactly as strong as those two propositions together, as
  [`Audit/TiedRule.lean`](Audit/TiedRule.lean) proves. David Hilbert took the remaining angles of
  side-angle-side as an axiom; [I.4's commentary](mishnah/I/04.md) tells the story.
- **Euclid's postulates stay postulates.** Where a tacit rule would have made a postulate provable, the rule
  was weakened and the postulate kept.
- **The set is frugal, not minimal.** Whether any of the <!-- count:axioms -->42<!-- /count --> could be spared is left to Lean proofs after
  this release, and these notes call no axiom independent.

<!-- disclosure:system-e -->
Our tacit rules follow System E, the formal system of Jeremy Avigad, Edward Dean and John Mumma ("A formal
system for Euclid's *Elements*", *The Review of Symbolic Logic* 2(4), 2009). Their paper worked out, rule by
rule, what Euclid reads off a diagram, and our list begins from theirs; the form of our rule of superposition,
an elimination rule, is their idea. We read the paper beside LeanEuclid (Logan Murphy, Kaiyu Yang, Jialiang
Sun, Zhaoyu Li, Anima Anandkumar and Xujie Si), which carried System E into Lean; the sides and angles our rule
of superposition keeps follow its combined form. We follow System E in its words and the shape of its rules,
and we do not copy it: [AXIOMS](AXIOMS.md), section 4, sets our set beside theirs, rule by rule. Every rule of
theirs that a proof of ours uses is here, as an axiom, a theorem or a definition, and one of our 42, that
every circle has a centre, answers to none of theirs. Thank you all.
<!-- /disclosure -->

## How it is checked

**Lean.** Lean's kernel checks every proof, and no proof holds a `sorry`. Every axiom is a Lean `axiom`, so
Lean itself reports what each proof rests on. `Certificate/Facts.lean` writes that report as `facts.json`,
which `v1 chain` makes again and compares (control E09); the pages and [CERTIFICATE](CERTIFICATE.md) are
written from it by `v1 render`, and compared again the same way (controls E13 and X03).

**The release checker.** [`v1`](v1/README.md), a plain Lean 4 program shipped in this tree, decides whether
Book I may be released; [Run it](README.md#run-it) says how to build a copy outside the tree and run it. It
rebuilds the proofs and replays them in the kernel; checks that every axiom is one of the <!-- count:axioms -->42<!-- /count --> as the lock has
it; checks that Heath's words, the Lean, the pages and the links agree; and checks each link of the chain
from Heath's page to the release, each as a control that names what it rests on. `v1 chain --release v1` runs every control that the registry pinned in v1 demands (v1's README gives their number), and v1 refuses the release unless all of them pass. `v1 tag`, which makes the release decision, runs that whole chain and adds nothing
of its own (control X10). No Python or shell script is in this release: `v1 cut` refuses them.
`v1 chain --controls` proves each control on its fixtures, a clean one it must find green and a planted-bad
one it must find red. Those fixtures, under `v1/testdata/`, are held in the development repository and not in
this public cut, so on this cut it does not pass. `v1 chain --release v1` and `v1 tag` prove the controls
first in the same way, and so do not pass on this cut either. The whole-book node, `wholebook:I`, waits for
the three whole-book reads, each bound to the copy it read, and the release node, `release:v1`, waits for
those reads and for the owner's word, bound to the tree it is given for. The three readers read the book
only after every proposition's reads pass. On this cut alone both nodes are red because the outside
evidence is absent. With that evidence supplied, the whole-book node can pass before the owner gives
the word for release.

**The reads.** Before the whole-book reads, each proposition must pass a cold read against
Heath's page by readers of two families of AI model, Anthropic's Claude and OpenAI's GPT.
The five vetoes are: a statement that misses part of Euclid's enunciation; a conclusion
already supplied beneath the proof where Euclid earns it; a source claim contradicted by
the printed source; a route label that omits a departure or claims "Euclid's argument"
despite a departure; and an unproved statement or a false claim about the Lean. Any veto fails
a proposition, whatever its score; disclosure alone does not cure it, and only the edition's owner may
settle such a finding, which the record then states (`settled`) and the page reports as settled, not cleared. A unit read must
also be complete, have no missing supply that blocks a required veto or non-veto
scoring test, and score 95 or more. `v1 chain` holds each proposition's reads to the bytes
read, one family at a time (controls E19 and E20).
Only after all 48 pass may the book be read whole, cold, by three readers from three
families of AI model, Anthropic's Claude, OpenAI's GPT and Google's Gemini. Each uses the whole-book rubric. Release requires at least 94 from
each and no shared open gap other than standing items, which still cost points. `v1 tag`
refuses the release unless the three reports are there, one from each family, each bound
to the copy read (control X09).

<!-- disclosure:family-1-opus -->
One family's reads, of each proposition and of the whole book, use Claude Opus, replacing Claude Fable
as originally planned.
The unit reads recorded in this release were made by Claude Opus 5.5 and GPT-6 Astra (Codex), whom the records'
`reviewer` lines name by model id, `claude-opus-5-5` and `gpt-6-astra`. The same rubric and threshold apply to all readers within each
kind of read; unit reads and whole-book reads have different rubrics. Google's Gemini also made unit reads, some at
earlier versions: they are advisory, findings only, and are neither recorded nor counted.
<!-- /disclosure -->

What the checks do not show: that the axioms are true of the plane, or that no other proof could rest on
fewer. "This proof uses Postulate 5" is not "this proposition needs it".

## Names since `book-III`

`book-III`, of 17 October 2026, is an older release tag. Nine names it declared are removed, with no
deprecated alias; [the README](README.md#use-it) names them, says why, and points to what does their work
now. Another 26 names that `book-III` declared are deprecated, not removed: each still works, and Lean warns at every use and names its replacement, or says there is none (`Elements/Deprecated.lean` holds them, and holds deprecated names added after `book-III` too). I.5's statement changed on 26 November 2026, by an approved correction, and keeps its name, `Elements.BookI.Prop5`: it took the equal sides produced beyond the base as hypotheses, `(hD : Between A B D) (hE : Between A C E)`, for both its clauses, and it now proves the angles at the base with no D and E, and the angles under the base for any D and E on AB and AC produced (`∀ {D E : Point} (hD : Between A B D) (hE : Between A C E), ∠ C B D = ∠ B C E`). No declaration keeps the old form, for it follows at once: a proof that applied it to D and E writes `⟨(Prop5 hABC hAB).1, (Prop5 hABC hAB).2 hD hE⟩`. `Prop5.base`, the angles at the base alone, keeps its statement. `Prop43` (I.43) keeps its name and has a new statement: until 26 November 2026 it stated Euclid's figure alone, the parallelograms about the diameter meeting at one point of it; it now states that case and then Proclus's two further cases, the parallelograms apart and overlapping, as one conjunction. Its former statement stands, word for word, as the new companion `Prop43.special`, and the two further cases still stand as `Prop43.apart` and `Prop43.overlap`. `Prop39`, `Prop40`, `Prop45` and `Prop47` (I.39, I.40, I.45 and I.47) keep their names and have new statements: on 16 November 2026 the general forms of the four, until then companions beside them (`Prop39.general`, `Prop40.general`, `Prop45.outline` and `Prop47.general`), were put under the main names, and the narrower statements the main names held until then stand as the companions `Prop39.special`, `Prop40.special` and `Prop45.pair`, and as `Prop47.special`, deprecated on 5 December 2026. Its six outward-side hypotheses were unused: `Prop47` proves the same area equality from the three squares alone. `Prop47.special` keeps its statement in `Elements/Deprecated.lean`, but leaves the companion and frozen lists; a proof that used it calls `Prop47` and drops those six arguments. The general forms' four former names, added after `book-III`, stay as deprecated aliases of the main names. `Prop47` changed again on 20 November 2026, and `Prop48` (I.48) with it; both keep their names. Until then each took, beside each of its three squares, that the square's far corners lie on one side of its base (`hDE`, `hFG` and `hKH` in `Prop47`, since 16 November; `hPQ`, `hRS` and `hTU` in `Prop48`). A square has been a figure since 16 November 2026 (`Square.iff_figure`), which gives that side, so both now take the squares alone, and a proof that applied the earlier form drops those three arguments. `Prop48.sq`, a companion added on 16 November 2026, states I.48 in terms of squares on straight lines: for a triangle ABC, `sq B C = sq B A + sq A C` implies `∠ B A C = ∟`. I.11's former companion `Prop11.euclid`, added after `book-III`, kept its name and took a new statement by an approved correction of 28 November 2026: until then it gave a point F with the angle PCF right for every other point P of AB (`∃ F : Point, ∀ P : Point, Collinear A B P → P ≠ C → ∠ P C F = ∟`), and did not say that F is off AB, nor even that F is not C; from that day it gave a point F off AB such that CF is at right angles to AB (`∃ F : Point, ¬ Collinear A B F ∧ ∀ P : Point, Collinear A B P → P ≠ C → ∠ P C F = ∟`), as Euclid's CF, set up on AB, is. Its hypotheses were unchanged. On 5 December 2026 the Q-free statement became the main name `Prop11`: it takes only AB and C, with no given Q. The former main statement, including its binders and the choice of Q's side, stays word for word as `Prop11.construction`, a helper of I.11: a proof that applied `Prop11` to Q writes `Prop11.construction`. `Prop11.euclid` is now a deprecated alias of `Prop11` in `Elements/Deprecated.lean` and leaves the companion and frozen lists; a proof that used its conclusion from before 28 November takes the new statement's second clause, `(Prop11 hAB hC).imp fun _ h => h.2`. The two retired companions reduce the frozen Book I list from 67 to 65 entries.
On 5 December 2026 `Elements.BookI.Prop1` (I.1) keeps its name and states Euclid's problem alone: `theorem Prop1 (A B : Point) (hAB : A ≠ B) : ∃ C : Point, Equilateral A B C`. Its former statement, with a given point P and the choice of P's side when P is off AB, stays word for word in the helper `Prop1.construction`, together with its construction and proof. A proof needing only the triangle drops P and the side clause; a proof needing its side calls `Prop1.construction A B hAB P`. The frozen list still has one entry for I.1.
On 5 December 2026 `Elements.BookI.Prop32` (I.32) keeps its name and gives the angle sum from the triangle alone. The exterior-angle clause alone quantifies over D: `(∀ {D : Point}, Between B C D → ∠ A C D = ∠ C A B + ∠ A B C) ∧ ∠ A B C + ∠ B C A + ∠ C A B = ∟ + ∟`. A proof using `(Prop32 hABC hBCD).1` writes `(Prop32 hABC).1 hBCD`; one using `(Prop32 hABC hBCD).2` writes `(Prop32 hABC).2` and need not produce D. `Prop32.produced` keeps the former statement and Euclid's proof as a helper, not a frozen-list entry.
<!-- slot:T8S -->
The list of statements changed since `book-III` is not yet complete: I.5's, I.39's, I.40's, I.43's, I.45's and I.47's are named above, with I.1's, I.11's and I.32's changes of 5 December 2026, I.48's of 20 November 2026 and that of I.11's former companion `Prop11.euclid`, and a full comparison with `book-III`'s statements is not part of this release, so a user of `book-III` may meet a changed statement not named here. A Lean user of `book-III` changes each name Lean warns of as the warning says, each removed name as the README says, each application of `Prop5` to D and E to the form given above, each citation of `Prop43` for Euclid's figure to `Prop43.special`, and each citation of `Prop39`, `Prop40`, `Prop45` or `Prop47` for the narrower statement it held until 16 November 2026 to `Prop39.special`, `Prop40.special`, `Prop45.pair` or `Prop47`, respectively (for `Prop47`, drop the six outward-side arguments).

## What is not yet done

The review of Book I and the owner's sign-off are finished before the release is tagged. Each of the 48
propositions must pass two cold reads, one by a reader of each family, bound to the proof, commentary, figures,
further reading and lemma files released; `v1 tag` refuses the release unless all pass. The records in
[`review/I/`](review/I) carry the readings of those reads ([`review/SCHEMA.md`](review/SCHEMA.md)), and the
acceptance record (`docs/reports/acceptance-book-I.md`, which `v1 cut` writes into each cut) lists, record by
record, whether its reading is of the proof in the cut and what lacks a reading. The whole-book reads of the
release start only when every record's readings are of its unit's files as released, and `v1 tag` refuses the release unless
each of the three readers gives the book at least 94 and the last line of these notes carries the owner's name.

- **Books II and III's reader pages** are not included in this release.
- **Seven of the release checker's process conditions wait for Book II.** They judge how the project works, not the
  book: its commitments and records keeping pace with its work; its leak guard; its ledger of standing requirements;
  the protection of its reads; the impact of each change; its work engine's rules, repair cards and release steps;
  and its branch reviews. The owner has ruled that they are due before work on Book II starts. In a release run `v1`
  still runs their checks, prints each one that does not pass, and does not refuse this release on a failing result;
  a missing check or one that does not finish still holds it. [`v1/README.md`](v1/README.md) names them.
- **The list of statements changed since `book-III` is not yet complete.** I.5's, I.39's, I.40's, I.43's,
  I.45's and I.47's are named above, with I.1's, I.11's and I.32's changes of 5 December 2026, I.48's of
  20 November 2026 and that of I.11's former companion `Prop11.euclid`; a full comparison with `book-III`'s
  statements is not part of this release, so a user of `book-III` may meet a changed statement not named
  here.
- **Whether the <!-- count:axioms -->42<!-- /count --> can be fewer is not settled.** No axiom's independence of the others is proved in Lean
  yet, Postulate 5's among them.
- **The comparison with System E is not a Lean theorem.** It is made rule by rule in [AXIOMS](AXIOMS.md),
  section 4.
- **The formal model is not in this release.** [AXIOMS](AXIOMS.md) says what it checks; it is kept in the
  private development repository, because it is a Lean package of its own, built with Mathlib, while this
  edition has no dependency at all.

---

Signed for release by Jack Challis.
