# Stoicheia

*Euclid's Elements in Lean, sentence by sentence.*

Στοιχεῖα, *Stoicheia*, "Elements", is Euclid's title for the book that taught geometry for more than two thousand years. Abraham Lincoln, in the short autobiography he wrote in 1860, said of himself: "He studied and nearly mastered the Six-books of Euclid, since he was a member of Congress." The book turns up in his debates and his letters too, as [Lincoln and Euclid](docs/lincoln.md) tells. This project carries the same book into [Lean](https://lean-lang.org), a programming language that checks mathematical proofs, so that Euclid's steps are checked by a machine that can't be talked into anything.

Lincoln's autobiography is in Roy P. Basler (ed.), [*The Collected Works of Abraham
Lincoln*](docs/lincoln.md#basler1953collected), vol. 4, p. 62; his uses of Euclid in
vol. 3, pp. 186 and 375. These passages were found through Glenn W. LaFantasie,
["Lincoln, Euclid, and the Satisfaction of Success"](docs/lincoln.md#lafantasie2020satisfaction),
*Journal of the Abraham Lincoln Association* 41, no. 1 (2020): 24–46, pp. 24 and 43–44.

For every proposition of Book I you get:

- **Euclid's words**, in Sir Thomas Heath's 1908 translation (public domain).
- **Two figures**: one "at a glance", in the bold red, yellow and blue of Oliver Byrne's 1847 Euclid, to show the idea before you read a word; and Heath's figure, redrawn, to follow the proof by. Both carry Heath's letters, the names the Lean uses too, so you can pass from one to the other.
- **The proof in Lean**, written to follow Euclid sentence by sentence. Each of his sentences is a comment, and the Lean beneath carries it out, sometimes several sentences together. Where the Lean takes another step, or leaves a passage in Euclid's words with no Lean beneath it (as in I.4), the page says so beside the listing.
- **A certificate**, computed by Lean itself, of exactly what the proof rests on: which postulates, which common notions, and which of the many things Euclid takes for granted without saying so.
- **A mishnah**: our commentary on why Euclid's proof, and ours, look as they do.

The proofs use no coordinates, real numbers or complex numbers; only "The modern way", a paragraph that closes a commentary where one helps, reaches for them. The geometry is the geometry Euclid wrote, the kind Lincoln would recognise. Lengths, angles and areas are *magnitudes*, which in our foundations can be added and compared and nothing more; the *Elements* also compares magnitudes by ratio, in Books V and VI.

## Where things stand

| | |
|---|---|
| **Book I** | <!-- scope:I -->**All 48 propositions proved in Lean**, every one as Euclid states it, or for [I.40](book/I/40.md) as the text states it. 16 proofs follow Euclid's argument, 31 follow it with one or more steps changed ([I.2](book/I/02.md), [I.4](book/I/04.md), [I.6](book/I/06.md), [I.7](book/I/07.md), [I.8](book/I/08.md), [I.11](book/I/11.md), [I.14](book/I/14.md), [I.15](book/I/15.md), [I.22](book/I/22.md), [I.23](book/I/23.md), [I.24](book/I/24.md), [I.27](book/I/27.md), [I.28](book/I/28.md), [I.30](book/I/30.md), [I.31](book/I/31.md), [I.32](book/I/32.md), [I.33](book/I/33.md), [I.34](book/I/34.md), [I.35](book/I/35.md), [I.36](book/I/36.md), [I.37](book/I/37.md), [I.38](book/I/38.md), [I.39](book/I/39.md), [I.41](book/I/41.md), [I.42](book/I/42.md), [I.43](book/I/43.md), [I.44](book/I/44.md), [I.45](book/I/45.md), [I.46](book/I/46.md), [I.47](book/I/47.md), [I.48](book/I/48.md)) and [I.40](book/I/40.md)'s follows the argument Heath prints, with one or more steps changed; each page says how. In [I.4](book/I/04.md) and [I.8](book/I/08.md) our tacit rules supply one or more steps of a proof of each proposition, and our proofs rest on them. Over the other axioms, our tacit rule `superposition` is exactly as strong as [I.4](book/I/04.md) and [I.8](book/I/08.md) together: it proves each, and they together prove it. [The overlap catalogue](docs/reports/overlaps.md) gives each. Our proofs of 29 propositions do not use the parallel postulate: I.1–I.28 and I.31. The first proof that does is I.29's, just where Euclid first calls on it.<!-- /scope --> Four problems, I.22, I.23, I.44 and I.46, also take a point off the given straight line, to name the side on which the figure is made, which Euclid leaves to his figure. In addition, the problems given a rectilineal angle, I.9, I.23, I.42, I.44 and I.45, take it as three points forming a triangle. [Read Book I →](book/I/index.md) |
| Books II–XIII | To come, one book at a time. |

The Lean files for Books II and III (`Elements/BookII/` and `Elements/BookIII/`) stay in this Book I edition because `Elements.lean` and `Certificate/Facts.lean` import all three books together. Release forecasts for later books live in the development repository and are not included in this public cut; [the release notes](RELEASE-NOTES.md#what-is-not-yet-done) say where Book I's review and release stand.

## Read it

Start with [the definitions, postulates and common notions](book/I/front.md), then [Proposition 1](book/I/01.md). Every page of Book I reads the same way: Euclid's statement, with a line saying what the Lean statement covers; his figure; his proof; then the mishnah, the Lean, and what it rests on.

Here is the heart of I.1. Euclid's sentences are the comments:

```lean
  -- With centre A and distance AB let the circle BCD be described; [Post. 3]
  obtain ⟨BCD, hA_BCD, hB_BCD⟩ := Postulate3 A B hAB
  -- again, with centre B and distance BA let the circle ACE be described; [Post. 3]
  obtain ⟨ACE, hB_ACE, hA_ACE⟩ := Postulate3 B A hAB.symm
  -- and from the point C, in which the circles cut one another, …
  have hmeet := circles_meet hB_BCD (centre_inside hA_BCD) (centre_inside hB_ACE) hA_ACE
  -- …
  -- Now, since the point A is the centre of the circle CDB,
  -- AC is equal to AB. [Def. 15]
  have hAC : ‖A C‖ = ‖A B‖ := Definition15 hA_BCD hC_BCD hB_BCD
```

That `circles_meet` is a step Euclid never justifies. Heath: "It is a commonplace that Euclid has no right to assume, without premising some postulate, that the two circles *will* meet in a point C." In our foundations it has to be a named rule, and so it appears on I.1's page, under "What it rests on".

To read further, a page may end with a line or three chosen for its proposition, and [the reading list](docs/reading.md) gathers books, papers and a few web pages by theme, from Proclus and Hilbert to Lean, marking the ones free online.

## What Euclid takes for granted

The foundations are in [`Elements/Foundations/`](Elements/Foundations), and [the page of axioms](AXIOMS.md) lists every axiom in one plain sentence, with the first proposition whose proof rests on it:

- [**Postulates**](Elements/Foundations/Postulates.lean): Euclid's five, each a Lean `axiom`.
- [**Common Notions**](Elements/Foundations/CommonNotions.lean): Common Notion 4 is a theorem only as substitution of equals. In I.4 and I.8, once the proof has shown where the corner laid down falls, Common Notion 4 carries the kept parts over to the triangle DEF.
- [**Definitions**](Elements/Foundations/Definitions.lean): the ones that do work in the proofs. Definition I.15 (all radii of a circle are equal) is really an axiom, and is treated as one. [Book II's](Elements/Foundations/DefinitionsII.lean) are the rectangle contained by two straight lines and the square on one, defined, not assumed; [Book III's](Elements/Foundations/DefinitionsIII.lean) are equal circles, the same circle (two circles with the same points), a straight line touching a circle, circles cutting and touching one another, read at the point where they meet, a circumference measured by twice the angle that stands on it at the circumference, and the angle at the centre standing on that circumference, which may be two right angles or more.
- [**Tacit rules**](Elements/Foundations/Tacit): what Euclid reads off his figures without saying so, and how magnitudes add and compare. <!-- count:tacit-rules:Word -->Thirty-six<!-- /count --> remain axioms. <!-- count:rules-now-proved:Word -->Forty-six<!-- /count --> are now theorems. For example, producing a straight line from an interior point to the circumference in both directions proves that it cuts the circle. Their [derivations and homes](docs/FORMALIZATION.md#rules-now-proved) distinguish what is proved from what remains assumed. Most follow, rule by rule, the System E of Jeremy Avigad, Edward Dean and John Mumma, which was designed to capture exactly how Euclid reasons from a diagram; the laws of magnitude are its §3.5. Superposition is one rule, an elimination rule as System E's are, with its combined form adapted from LeanEuclid, and is allowed only in I.4 and I.8: where two given triangles ABC and DEF have DE equal to AB and FD to CA, and either the angle EDF equal to the angle BAC or EF equal to BC, a proof that two magnitudes are equal may suppose ABC applied to DEF, A on D and B on E, its third corner on F's side of DE. I.8 applies the rule with the triangles named BCA and EFD, placing B on E and C on F, with the remaining corner on D's side of EF. The rule gives no point, and I.4 and I.8 show where the corner falls: I.4 that it is F, by two reductions to the impossible where Euclid gives only a "because" (a departure its page names), and I.8 that it is D, by I.7, as Euclid does. It assumes that the triangle laid down keeps its area, as it keeps its sides and angles, which is how I.4 comes by its equal triangles; beside the other axioms it is exactly as strong as I.4 and I.8 together, as [`Audit/TiedRule.lean`](Audit/TiedRule.lean) proves ([its file](Elements/Foundations/Tacit/Superposition.lean) and [the page of axioms](AXIOMS.md#2-superposition) say more). One rule is our own: every circle has a centre (`exists_centre`), which Euclid's definition of a circle presupposes (Definitions I.15 and I.16) and which we assume and do not prove; that a circle's radius is not nothing (`radius_ne_zero`), which Euclid presupposes when he draws every circle with a distance (Postulate 3), is proved from System E's Metric 1.

Because every assumption is a Lean `axiom`, `#print axioms` lists exactly what a proof rests on, and [`Certificate/Facts.lean`](Certificate/Facts.lean) turns that into the certificate. One famous question has a mechanical answer: whether our proof of a proposition uses the parallel postulate. [`Certificate/ReleaseI.lean`](Certificate/ReleaseI.lean) and `v1 prove` fail if any Book I proof before I.29 (or I.31) does. Whether some other proof could do without it is a different question, which the certificate does not answer.

Proposition by proposition, the steps Euclid takes without a word, and the rule or lemma that fills each one, are gathered for Book I in [the Book I gap catalogue](docs/reports/gaps-book-I.md), with the names of those who noticed them first, where we know.

## What the checks show

Each check in the table runs on this cut alone, with nothing from outside it but the toolchain that [Run it](#run-it) installs, and passes or fails on the cut's files. The last row names records, not a command. The release itself is decided by further commands of `v1` that need files this cut does not hold: [Release checks that need the development repository](#release-checks-that-need-the-development-repository) names them, and none of them can pass on this cut alone. `v1` has more subcommands than the table names.

| Evidence | What it shows | What it does not show |
|---|---|---|
| **Lean's kernel accepts the proofs** (`lake build`, `lake build Audit`) | Every Lean statement in `Elements/` and `Audit/` follows, by steps Lean's kernel has checked, from the axioms its proof rests on | That the statement says what Euclid says, or that the axioms are true of the plane |
| **Release proof, lock, environment audit and kernel replay** (`v1 prove`) | Stages a clean copy of the tree, builds every shipped Lake library (`Elements` and `Audit`), evaluates [`Certificate/ReleaseI.lean`](Certificate/ReleaseI.lean) (checking Book I's frozen statements, Postulate 5 boundary before I.29 and on I.31, superposition restricted to I.4 and I.8, citation order, and zero `sorryAx`), evaluates [`Certificate/Facts.lean`](Certificate/Facts.lean) against [`Certificate/axioms.lock`](Certificate/axioms.lock) (all <!-- count:axioms -->42<!-- /count --> locked axioms, their exact statements, and every locked `[vocabulary]` definition), walks every declaration in every non-toolchain module of the built environment to reject any `sorryAx` (unused declarations, instances, and `warn.sorry false` included) or unlocked axiom regardless of namespace, and replays the full compiled environment of `Elements` from scratch through Lean's kernel with `leanchecker --fresh Elements` | Anything about mathematical meaning or consistency of the axioms; independence from a fault in Lean's own kernel or logic (`leanchecker` runs Lean's kernel); or protection against a hostile elaborator running during `lake build` |
| **Text, fidelity, name, link and unit agreement** (`v1 agree`) | Always stages and rebuilds current Lean sources before checking, enforces all 48 Book I propositions (I.1–I.48), resolves each actual `Elements.BookI.Prop<n>` declaration's docstring and source range from Lean to verify Heath's enunciation and `--` proof comments word for word, resolves every Lean name cited in Book I pages and comments (including guillemet-quoted, multiline and comma-listed spans), checks every relative Markdown/HTML link, image and anchor across all Markdown files in the cut outside `v1/`, and verifies recursive single-owner coverage of Book I files in `units/units.json` | That the Lean beneath each Heath comment semantically carries out Euclid's argument (it checks wording and name resolution, not meaning); nor `[review]` stamp freshness, which `v1 chain` checks |
| **The overlap audit** (`lake build Audit`, also built and audited by `v1 prove`) | The [overlap catalogue](docs/reports/overlaps.md) has <!-- count:overlaps-current:word -->four<!-- /count --> current rows. In two, `Tacit.superposition` places `A` on `D`, `B` on `E` in I.4 and `B` on `E`, `C` on `F` in I.8 on the same side of the base while keeping the sides, angles and area of `ABC`, so once each proof shows the third corner coincides (`F'` with `F` in I.4; `G` with `D` in I.8), the kept parts supply I.4's four equalities and I.8's apex angle. In a third, `exists_centre` supplies a centre for two steps of III.1. In the fourth, `Audit.superposition_of_I4_I8` in [`Audit/TiedRule.lean`](Audit/TiedRule.lean) proves the whole superposition rule from I.4 and I.8 over the other axioms. The audit lemmas `Audit.I_4_steps`, `Audit.I_8_angle`, [`Audit/Centre.lean`](Audit/Centre.lean), near misses and retained derivations compile with their Lean-reported axiom lists pinned | That there are no other overlaps: the catalogue records a search, not a proof of exhaustiveness |
| **Public cut assembly** (`v1 cut`) | `v1 cut` copies the files selected by [`v1/book-I-include.txt`](v1/book-I-include.txt) into a manifest-hashed (`MANIFEST.tsv`) cut, refusing `.py`/`.sh` scripts, reserved `MANIFEST.tsv` collisions, and symlinks or non-regular files | What the files it copies say: it selects them by the include list and refuses them by kind, not by content |
| **The Book I review records** ([`review/I/`](review/I)) | Reviewers have read each Book I Lean statement and argument against Euclid's enunciation and proof, recording scope, route, representation and passage departures ([schema](review/SCHEMA.md)) | A machine check of meaning: a record is a reader's judgment, and a reader can be wrong; every reviewer currently named in `review/I/` is an AI model |

With the toolchain that [Run it](#run-it) installs and nothing else from outside this cut, a stranger can run `lake build`, `lake build Audit`, `v1 prove`, `v1 agree` and `v1 cut` (Run it gives the steps for `v1 prove` and `v1 agree`): each passes or fails on the cut's files and shows what its rows of the table say.

Each proposition's page shows, under Euclid's enunciation, what its Lean statement covers and whose argument its proof follows, from its review record.

## Run it

1. Start at the edition root and run the commands that follow in order.
   Install Lean 4.35.0, the version `lean-toolchain` pins, from its release archive, checked by its bytes before anything in it runs. The pin is for Linux on x86_64; on another system, follow these steps in a Linux x86_64 machine or container. They need `curl`, `sha256sum`, `zstd` and `tar`, and stop at the first failure:
   ```sh
   curl -fL -o ../lean-4.35.0-linux.tar.zst https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst &&
   echo "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d  ../lean-4.35.0-linux.tar.zst" | sha256sum -c - &&
   zstd -dc ../lean-4.35.0-linux.tar.zst | tar -xf - -C .. &&
   export PATH="$(cd ../lean-4.35.0-linux/bin && pwd):$PATH" &&
   lean --version
   ```
   The SHA-256 is the digest GitHub publishes for that release asset. `sha256sum` prints `../lean-4.35.0-linux.tar.zst: OK`, or `FAILED` and stops the commands before the archive is unpacked; `lean --version` prints a line beginning `Lean (version 4.35.0,`. The commands below need only this toolchain, with no Python and no network. An editor's Lean extension installs `elan` and a toolchain without this check: read the Lean with it if you like, but run the commands below with the toolchain checked here, on your `PATH`.
2. Copy the plain-Lean checker `v1/` out of the edition, into a new folder beside it, and build it there, so that the checker you run is built outside the tree it checks:
   ```sh
   cp -R v1 ../stoicheia-v1
   lake --dir ../stoicheia-v1 build v1
   ```
   The folder `../stoicheia-v1` must not exist before the copy. This builds `../stoicheia-v1/.lake/build/bin/v1` from Lean's core library alone, outside the edition.
3. Check every proof, Book I's frozen statements and words, the <!-- count:axioms -->42<!-- /count --> locked axioms and locked vocabulary definitions, the full non-toolchain environment audit (`Elements` and `Audit`), and Lean's kernel replay:
   ```sh
   ../stoicheia-v1/.lake/build/bin/v1 prove .
   ```
   This stages a clean build in `.v1-work/`, builds every shipped library (`Elements` and `Audit`), runs `Certificate/ReleaseI.lean`, `Certificate/Facts.lean` against `Certificate/axioms.lock`, the whole-environment `sorryAx`/axiom audit, and `leanchecker --fresh Elements`, and leaves your checkout untouched. On success it exits 0 and prints one line beginning `v1 prove: PASS:`.
4. Check that Book I's text agrees with the Lean — Heath's words in every `Elements.BookI.Prop<n>` docstring and proof comment, every Lean name cited in the pages and comments, every relative link and anchor across the cut's Markdown files outside `v1/`, and recursive single-owner unit coverage in `units/units.json`:
   ```sh
   ../stoicheia-v1/.lake/build/bin/v1 agree .
   ```
   On success it exits 0 and prints one line beginning `v1 agree: PASS:`.
   `v1` has more subcommands than these two; see [`v1/README.md`](v1/README.md).

**Try breaking it.** In [`Prop01.lean`](Elements/BookI/Prop01.lean), change `Definition15 hA_BCD hC_BCD hB_BCD` to `Definition15 hB_ACE hC_ACE hA_ACE` and run `lake build`. Lean refuses: B is the centre of the other circle, so the radii it gives are the wrong ones.

## Release checks that need the development repository

The release of Book I is decided by commands of `v1` that read files this public cut does not hold: the names `v1 scan` looks for and the findings it allows, the unit reads `v1 reads` checks, and the readers' reports and the owner's word that `v1 score` and `v1 tag` check. On this cut alone none of them can pass, and none is offered here as a check to run: they are the maintainers' checks, run in the private development repository. [`v1/README.md`](v1/README.md) says what each checks, and [`v1/GAPS.md`](v1/GAPS.md) what `v1 reads` and `v1 chain` need from outside the cut.

| Evidence | What it shows | What it does not show |
|---|---|---|
| **Leak scan** (`v1 scan`) | `v1 scan` scans the cut for plain-text credentials, e-mail addresses, home paths, private hosts, keyfiles and private names without echoing matched text | Obfuscated, split or encoded secrets, or semantic program behaviour |
| **Unit read freshness, score aggregation and release tagging** (`v1 reads`, `v1 score`, `v1 tag`) | `v1 reads` computes each Book I unit's exact dependency read set from the compiled tree and checks unit gate records and strict three-way owner settlements (exact `<folder>@<sha256>` read binding, regex match against evidence/findings, and `bound` file SHA-256). `v1 score` validates multi-family reader score reports using strict duplicate-key-free JSON parsing, exact quarter-point arithmetic, duplicate-reader rejection, and path-normalized shared-gap detection (exempting standing `S` items from shared-gap failure while still charging their points). `v1 tag` runs the release chain, then the owner's release gate on the chain's report, and adds nothing of its own; the gate checks the owner's word against the digest of the tree it reads | Machine verification of mathematical judgment: unit reviews, whole-book readings and owner settlements remain reviewer and owner judgments |

The [certificate](CERTIFICATE.md) and the [graph of who uses whom](GRAPH.md), drawn from Heath's references and from the Lean's own, are written by `v1 render`; `v1 agree` checks every relative link and anchor in them, but not the Lean names they cite. `v1 chain` covers those names: both files take them from `facts.json`, and the chain builds `facts.json` again from the Lean, red if any entry differs (control E09 of [`v1/chain/CONTROLS.toml`](v1/chain/CONTROLS.toml)), then writes the certificate and the graph again from it, red if either differs from the file here (controls X03 and X04). On this cut alone the chain's `certificate` and `graph` nodes are red all the same, for want of what the chain takes from outside the tree, as the next paragraph says.

`v1 chain` runs on this cut, as [`v1/README.md`](v1/README.md) shows, and prints each node's status and the cause of each failure or timeout. Its checks that read the Heath store, the evidence packet or the policy take them only from outside the tree, so on this cut alone their nodes are red, and so is every node downstream of them; [`v1/GAPS.md`](v1/GAPS.md) names them and says why.

`v1 reads` checks each unit's read set against the unit reads, which this cut does not hold, and needs two inputs from outside it: the gate rubric (`--gate FILE`) and the Heath store (`--heath DIR`: the Internet Archive's scans of Heath's volumes, or the lock of their digests). If either is absent, it names the keys it could not compute (`external_unchecked`) and exits 1, so it never passes without both.

`v1 chain --controls` proves each control of [`v1/chain/CONTROLS.toml`](v1/chain/CONTROLS.toml) on its fixtures, a clean one it must find green and a planted-bad one it must find red. Those fixtures, under `v1/testdata/`, are held in the development repository and not in this public cut ([`v1/book-I-include.txt`](v1/book-I-include.txt) leaves them out), so on this cut it does not pass. `v1 chain --release v1` and `v1 tag` prove the controls first in the same way, and so do not pass on this cut either.

The whole-book node, `wholebook:I`, waits for the three whole-book reads, each bound to the copy it read, and the release node, `release:v1`, waits for those reads and for the owner's word, bound to the tree it is given for. The three readers read the book only after every proposition's reads pass. On this cut alone both nodes are red because the outside evidence is absent. With that evidence supplied, the whole-book node can pass before the owner gives the word for release.

**Release gates in this cut.** Every check that guards a public Book I release tag is run by `v1 tag`, which runs the release chain, then the release gate on the chain's report, with the owner's word bound to the tree it reads, and adds nothing of its own; see [`v1/README.md`](v1/README.md). On this cut alone `v1 tag` does not pass: it needs the evidence packet and the policy, the controls' fixtures, and the readers' reports and the owner's word, none of which this cut holds. The private development repository's one CI workflow, `verify`, is not shipped in this public cut either; the paragraph below says what it requires.

The private development repository holds further checks not shipped in this public cut, among them an independent `nanoda` kernel check, Python fidelity/citation-sweep and negative-test scripts, numerical and hyperbolic model tests, and a Mathlib-backed formal Euclidean model (`model/`). It has one CI workflow, `verify`, which runs none of them: on each pull request into its main branch it reads Git objects alone, builds nothing, and requires that a change of content carry the recorded `v1` result of exactly that content, with `v1 prove` and `v1 agree` passing and no node of `v1 chain` newly red unless the change declares it. None of those files or scripts are included here.

## Use it

Stoicheia is a Lean library as well as a book, and a Lean project of yours can build on it. `stoicheia-book-I` is the name of the release of Book I, and the tag is made when that release is published. Until then, `git ls-remote --tags https://github.com/dodecaplex-co/stoicheia stoicheia-book-I` prints nothing, and main does not yet hold the files this page and the book's pages describe, so there is nothing to pin. After publication, pin your `lakefile.toml` to the release's tag as shown here:

```toml
[[require]]
name = "stoicheia"
git = "https://github.com/dodecaplex-co/stoicheia"
rev = "stoicheia-book-I"
```

A declaration not yet in a release may still be renamed or restated. Nine names that `book-III` declared are removed, with no deprecated alias, as a named exception to the rule for released names. Four are axioms, since an axiom kept under an alias would still be assumed: `Tacit.circle_eq`, `Tacit.area_congruent`, `Tacit.angle_le_two_right` and `Tacit.angle_eq_zero_of_same_ray`. Five are definitions: `CirclesTouch`, `TouchesInternally` and `TouchesExternally`, the words for touching said of whole circles, which the statements that used them now write out in full, and `Isosceles` and `RightAngledTriangle`, which nothing used. A proof of yours that used one of the nine will not find it, and nothing replaces it by name; [FORMALIZATION](docs/FORMALIZATION.md#names-and-how-they-change), sections 2 and 7, says why, and what does their work now. `book-III`, of 17 October 2026, is an older release tag, kept as history, and this edition has moved on since: the lock of `book-III` lists 87 axioms, where this edition's, `Certificate/axioms.lock`, lists <!-- count:axioms -->42<!-- /count -->.

In a `lakefile.lean` it is one line: `require stoicheia from git "https://github.com/dodecaplex-co/stoicheia" @ "stoicheia-book-I"`. Your `lean-toolchain` must name the same Lean, `leanprover/lean4:v4.35.0`. There is nothing else to download. In a new project, `lake build` fetches Stoicheia at that `rev` and builds the modules you import; in one that already has a `lake-manifest.json`, run `lake update stoicheia` first, which adds Stoicheia to the manifest and leaves your other dependencies as they are (a bare `lake update` would update them all). The same command moves you to another tag or commit once you change `rev`. Then import a proposition and use it; here I.20, that any two sides of a triangle are together greater than the third, gives one of its three inequalities:

```lean
import Elements.BookI.Prop20
open Elements

example {A B C : Elements.Point} (h : Elements.Triangle A B C) :
    ‖B C‖ < ‖B A‖ + ‖A C‖ := (Elements.BookI.Prop20 h).1
```

The notation `‖A B‖`, `∠ A B C`, `△ A B C` and `∟` is scoped in `Elements`; `open Elements` brings it in.

A proposition is `Elements.Book<book>.Prop<n>`, declared in the module whose name gives its number in two digits (I.1 is `Elements.BookI.Prop1`, in `Elements.BookI.Prop01`), and `import Elements` brings in every book. Its porism is `Prop<n>.porism`, and a companion, a theorem shown beside the proposition (its general form where our statement is narrower, an earlier statement kept for those who cite it, or a theorem that ties one of our definitions to a reading of Euclid's word), is `Prop<n>.<word>`, in the same module, but for thirteen companions declared elsewhere: `Prop30.unique`, in `Elements.BookI.HelpersParallels`; `Prop43.apart` and `Prop43.overlap`, in `Elements.BookI.HelpersComplements`; I.45's seven, `Prop45.append`, `Prop45.sum`, `Prop45.apart`, `Prop45.figure`, `Prop45.fan`, `Prop45.fan_boundary` and `Prop45.pair`, in `Elements.BookI.HelpersFan`; `Prop47.sq`, in `Elements.BookI.Squares`; and III.20's `Prop20.circumference` and `Prop20.general`, in `Elements.BookIII.CentreAngles`. The [certificate](CERTIFICATE.md) and [`book/I/`](book/I/index.md) list Book I's propositions, porisms and companions (a full multi-book `book/names.md` index is generated in the private development repository and not shipped in this cut). The theorems speak of the points, lines and circles of our foundations, which Lean knows through the axioms of [What Euclid takes for granted](#what-euclid-takes-for-granted) alone, so `#print axioms` on a theorem of yours lists what it rests on. A released name does not change without a deprecated alias for one release, save the nine names named above, and each release's notes record what changed ([FORMALIZATION](docs/FORMALIZATION.md#names-and-how-they-change), section 2).

## How it's built

| Where | What |
|---|---|
| [`heath/`](heath) | Book I in Heath's translation, transcribed from the 1908 scan and checked against the page images |
| [`Elements/Foundations/`](Elements/Foundations) | Postulates, common notions, definitions, tacit rules |
| [`Elements/Figure/`](Elements/Figure) | "Book Zero": small facts every figure needs, proved once |
| [`Elements/BookI/`](Elements/BookI), [`Elements/BookII/`](Elements/BookII), [`Elements/BookIII/`](Elements/BookIII) | One file per proposition, and beside them the files of shared steps: Book I's in its `Helpers*.lean` files and [`Squares.lean`](Elements/BookI/Squares.lean) ([the Book I brief](docs/briefs/book-I.md#shared-steps) names each); Book II's shared ground, rectangles and squares from Book I, in [`Rectangles.lean`](Elements/BookII/Rectangles.lean); and Book III's in [`Squares.lean`](Elements/BookIII/Squares.lean), [`Feet.lean`](Elements/BookIII/Feet.lean), [`Circumferences.lean`](Elements/BookIII/Circumferences.lean) and [`MixedAngles.lean`](Elements/BookIII/MixedAngles.lean), with its bridges and placement in the other files of [`Elements/BookIII/`](Elements/BookIII) |
| [`mishnah/`](mishnah) | The commentary, and Book I's introduction (`mishnah/intro/I.md`), shown on its index page |
| [`figures/`](figures) | The figures: the "at a glance" figures in Byrne's colours, and Heath's, redrawn; both carry his letters |
| [`Certificate/`](Certificate) | [`Facts.lean`](Certificate/Facts.lean), which computes the certificate from the proofs; [`axioms.lock`](Certificate/axioms.lock), the exact statement of every axiom and of every definition the axioms and the propositions are stated in, checked by `v1 prove`; and [`ReleaseI.lean`](Certificate/ReleaseI.lean), the conditions of the Book I release that Lean decides, for each entry of Book I |
| [`review/`](review) | A review record for each Book I proposition: what its Lean statement covers of Euclid's enunciation, whose argument the proof follows, how it represents his objects, and the commit the reviewer read ([the schema](review/SCHEMA.md)) |
| [`Audit/`](Audit) | Audit lemmas and pins, which no proof imports, each compiled with the axioms Lean reports for it pinned and audited by `v1 prove`. Among them: the derivations of propositions through rules that were once assumptions and are now theorems, kept and labelled, those that have become circular included; the near misses of our measure of circumferences, which are the equal measures of III.24's companion `Prop24.equalCircles` and of III.26, and III.27's companion `Prop27.of_measure` whole, proved without the hypotheses the measure leaves idle, and III.30 by the same measure, without III.28; the type and axioms of III.1's construction; the dependencies of I.4 and I.8, and of one ray for one angle with its three straight lines named, which the derivation of I.5 by Pappus' argument uses (I.4 uses Book Zero's `onRay_of_angle_eq`); the proof that the rule of superposition follows from I.4 and I.8 ([`TiedRule.lean`](Audit/TiedRule.lean)); and the Book Zero names that `book-III` declared and that are now deprecated, with their warnings ([`Deprecated.lean`](Audit/Deprecated.lean)). The [overlap catalogue](docs/reports/overlaps.md) says which of these bear on a current row |
| [`tests/`](tests) | In this cut one file, the audit regression [`r771-audit-test.lean`](tests/r771-audit-test.lean), which [the page of axioms](AXIOMS.md#the-tacit-rules-36) cites for the three rules that take a point clear of a finite list. Under one interpretation, in which there is a single point, it has Lean's kernel check that every other axiom holds and that those three fail, though their plain forms hold. No library of [`lakefile.toml`](lakefile.toml) builds it; `v1`'s control B-91 compiles it as a module of the cut; [the formalization standard](docs/FORMALIZATION.md#private-repository-checks-not-shipped-in-this-public-cut) gives the two commands that run it |
| [`v1/`](v1) | The plain-Lean Book I release checker and the public-cut include list ([`v1/book-I-include.txt`](v1/book-I-include.txt)); see [`v1/README.md`](v1/README.md) |
| [`book/`](book), [`CERTIFICATE.md`](CERTIFICATE.md), [`GRAPH.md`](GRAPH.md) | Pages written by `v1 render`: `v1 agree` checks their relative links and anchors, and the Lean names on Book I's pages (`book/I/`) |
| [`docs/`](docs) | The [formalization standard](docs/FORMALIZATION.md), [Book I's brief](docs/briefs/book-I.md), the [Book I gap catalogue](docs/reports/gaps-book-I.md), the [overlap catalogue](docs/reports/overlaps.md), [the reading list](docs/reading.md), [Lincoln and Euclid](docs/lincoln.md), and [the bibliography](docs/references.bib) |

A Lean proof needs only the *statements* of the propositions it cites, not their proofs. So once a book's statements are written, its propositions can be proved in any order, and many at once.

## Join in

There is plenty to do in [Book I](book/I/index.md): read a page and tell us where it could be clearer, check a quotation against Heath's scans, or improve a figure or a proof. [FORMALIZATION](docs/FORMALIZATION.md) explains the house rules.

## How it was made

Stoicheia is built with Claude (Anthropic's AI) working as a crew of agents. From the third voyage OpenAI's Codex joined the crew: Codex sailors proved I.26, I.28, I.30, I.32, all of I.33–I.48 and all of Books II and III, drew the figure Heath prints for each and wrote the first draft of its mishnah. Book I's other proofs are Claude's: I.1–I.3 came with the first commit, before the crew sailed, and Claude's sailors proved the rest. Claude's crew also had captains, who made the plans; first mates, who wrote statements and the scratch proofs that tested them; bosuns, who merged and reviewed the sailors' work; artists, who drew most of the at-a-glance figures in Byrne's colours and lettered them all; and inspectors, who audited Book I. Later edits, to proofs and records alike, came from both families. Each record's `reviewer` credits a reader; its `run` and `gate` fields, where present, describe its readings. Every Book I record's `restamp` line records the owner's sign-off for its stamps, which bind the files as they stood and the record's own readings, including `read`, `read_lean`, `gate`, `run`, `unread`, `reviewer` and `items`; the re-stamp itself reads nothing. Early planning also drew on conversations with ChatGPT; detailed crew logs and earlier outside-review history live in the private development repository and are not included in this public cut.

Lean's kernel checks every proof, and `v1 agree` checks that every Book I proof still quotes Heath word for word. Beyond that, three things rest on review rather than on a machine: the assumptions, which are all listed; whether each Lean statement says what Euclid says; and whether the Lean under each of his sentences does what it says. Each page says where either falls short of his. Every quotation in the commentary was checked against the scanned 1908 text, and [What the checks show](#what-the-checks-show) says what each kind of check establishes.

## Standing on shoulders

This project is a love letter to a long line of people who have read Euclid carefully, and it leans on all of them.

- **The text.** Euclid, of course. J. L. Heiberg, whose Greek text Heath translated. Sir Thomas L. Heath, whose 1908 translation and notes are the backbone of every page here. Proclus, whose commentary on Book I is still the first place to look, and Thomas Taylor, who translated it in 1788–89. Robert Simson, whose 1756 *Elements* Heath quotes again and again, and whose added sentence in I.24 our mishnah on that proposition builds on. John Casey, whose 1885 *First Six Books* is lovingly kept on Project Gutenberg, and Oliver Byrne, whose 1847 Euclid in colour is one of the most beautiful books ever printed; our "at a glance" figures borrow his palette and his idea that a picture can carry a proof's meaning before any letters do.
- **Readers' editions today.** David E. Joyce's [online *Elements*](https://mathcs.clarku.edu/~djoyce/elements/elements.html) and Richard Fitzpatrick's Greek–English edition, both wonderful companions.
- **The foundations of geometry.** David Hilbert and Alfred Tarski, who showed how to fill Euclid's gaps, and Robin Hartshorne, whose *Geometry: Euclid and Beyond* explains it all with great clarity. <!-- disclosure:system-e -->Above all, Jeremy Avigad, Edward Dean and John Mumma, whose System E is the source of our tacit rules. Each follows one of its rules, or LeanEuclid's correction of one, or merges two of them, save one of our own, that every circle has a centre: superposition is System E's two rules of superposition made one, its combined form adapted from LeanEuclid, and `area_eq_zero_of_collinear` merges its Metric 6 with half of Diagram-area 1 ([AXIOMS](AXIOMS.md), Table A).<!-- /disclosure -->
- **Euclid in proof assistants.** Michael Beeson, Julien Narboux and Freek Wiedijk, whose [*Proof-checking Euclid*](https://arxiv.org/abs/1710.00787) worked through all of Book I in Coq and HOL Light, together with the [GeoCoq](https://github.com/GeoCoq/GeoCoq) team. Logan Murphy, Kaiyu Yang, Jialiang Sun, Zhaoyu Li, Anima Anandkumar and Xujie Si, whose [LeanEuclid](https://github.com/loganrjmurphy/LeanEuclid) brought System E to Lean. We kept their careful rendering of the rules open beside the paper the whole time, and borrowed their corrections and the combined placement our superposition rule keeps (see [NOTICE](NOTICE)). André Hernández-Espiet and Alex Kontorovich, whose [synthetic_euclid_4](https://github.com/ah1112/synthetic_euclid_4) proves all of Book I in Lean 4 with every diagram step spelled out. Ariel Kellison, Mark Bickford and Robert Constable, whose [*Implementing Euclid's straightedge and compass constructions in type theory*](https://doi.org/10.1007/s10472-018-9603-0) builds Euclid's constructions in the intuitionistic type theory of the Nuprl proof assistant, and from it proves I.2 in its full generality. Tadd Mao, Tianjun Zhong, Dhruva Arekar, Yuming Feng, One An, Jiani Huang, Xujie Si and Ziyang Li, whose [*Does the Proof Prove It That Way?*](https://arxiv.org/abs/2608.15432) asks exactly the question this project cares about: whether a formal proof follows Euclid's own argument.
- **Lean.** Leonardo de Moura, Sebastian Ullrich, the Lean FRO and the whole Lean community. Patrick Massot's [leanblueprint](https://github.com/PatrickMassot/leanblueprint) and the Lean FRO's [Verso](https://github.com/leanprover/verso), by David Thrane Christiansen, showed us mathematics written out in prose beside its Lean, and inspired the way these pages are laid out. Lean's `leanchecker`, by Kim Morrison and Ullrich, which began as Morrison's [lean4checker](https://github.com/leanprover/lean4checker), replays `Elements` in `v1 prove`; Chris Bailey's [nanoda](https://github.com/ammkrn/nanoda_lib) and Henrik Böving's `leanexport` check exports in the private development repository (not shipped in this public cut). We are very grateful for all three.
- **The keepers of the books.** The Internet Archive, Google Books and Stanford University Libraries, whose copies of Heath we read from; Cornell University Library, whose scans of Casey are the ones Project Gutenberg's edition was made from; Project Gutenberg and its Distributed Proofreaders, among them Joshua Hutchinson and Keith Edkins, who prepared that Casey, and Richard Tonsing, who revised it; the Perseus Digital Library.
- **The logo.** Raphael's *School of Athens* (1509–1511), in Marie-Lan Nguyen's photograph on Wikimedia Commons. Euclid's slate has become a laptop, and he is drawing I.47. See [assets/CREDITS.md](assets/CREDITS.md).

Full references are in [docs/references.bib](docs/references.bib).

## License

The Lean code (including `v1/`) is under the [Apache License 2.0](LICENSE). Our own prose and figures are under [CC BY 4.0](LICENSE-PROSE.md): `mishnah/`, `reading/`, `figures/`, `docs/`, our parts of `assets/`, the README, and the pages under `book/` apart from Heath's text and the Lean. Heath's 1908 translation and Euclid himself are in the public domain. Anyone may use any of it; we'd love to hear if you do.
