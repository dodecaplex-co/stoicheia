import V1.Chain.Types

/-!
# The release's executable conditions

R771.7 retires the Python list; R557 makes the release the controls' release.
These 88 rows retain the three aliases (85 distinct conditions). Gate patterns
come from X10's emitted keys and its readers' anchors; coverage holds this table
to the installed map (R482). This module does no IO.
Seven book-II rows are judged and printed, required by neither ready nor the tag; deferred edges derive from the table.
-/

namespace V1.Release

open V1.Chain

/-- Work must precede preparation; acts precede writing; after rows bind its output; book-II rows are required by neither. -/
inductive ConditionClass where
  | work | act | after | bookII
  deriving Repr, BEq, Inhabited

def ConditionClass.text : ConditionClass → String
  | .work => "work" | .act => "act" | .after => "after" | .bookII => "book-II"

/-- Failures before an evaluation: map drift, controls proof, or unusable inputs. -/
inductive BadInputClass where
  | map | controls | input
  deriving Repr, BEq, Inhabited

def BadInputClass.text : BadInputClass → String
  | .map => "map" | .controls => "controls" | .input => "input"

/-- What a row reads from one evaluation, without running or repeating any check. -/
inductive Judge where
  | badInput (cls : BadInputClass)
  | timeout
  | allNodes
  | missingEdge
  | selector
  | gateKeys (pats : Array String)
  | checks (names : Array String)
  | edgeIds (ids : Array String)
  | edgeKeys (ids pats : Array String)
  deriving Repr, BEq, Inhabited

/-- One named refusal, its phase, prerequisites and historical alias, in release order. -/
structure Condition where
  id : String
  kind : String
  cls : ConditionClass
  text : String
  judge : Judge
  needs : Array String := #[]
  alias? : Option String := none
  deriving Repr, Inhabited

/-- The chain map is the map the control files generate. Keep its refusal explicit in the release list (R557). -/
private def conditionC1 : Condition := {
  id := "C1", kind := "cli", cls := .work
  text := "The chain map is the map the control files generate"
  judge := .badInput .map
  needs := #[], alias? := none }

/-- The running checker's controls prove: CONTROLS.toml is the emit, every fixture readable. Keep its refusal explicit in the release list (R557). -/
private def conditionC2 : Condition := {
  id := "C2", kind := "cli", cls := .work
  text := "The running checker's controls prove: CONTROLS.toml is the emit, every fixture readable"
  judge := .badInput .controls
  needs := #[], alias? := none }

/-- Flags, work folders, Heath store and packets are usable (outside the tree, no overlap). Keep its refusal explicit in the release list (R557). -/
private def conditionC3 : Condition := {
  id := "C3", kind := "cli", cls := .work
  text := "Flags, work folders, Heath store and packets are usable (outside the tree, no overlap)"
  judge := .badInput .input
  needs := #[], alias? := none }

/-- No edge times out. Keep its refusal explicit in the release list (R557). -/
private def conditionC4 : Condition := {
  id := "C4", kind := "cli", cls := .work
  text := "No edge times out"
  judge := .timeout
  needs := #[], alias? := some "E20" }

/-- Every node but release:v1 is green (the aggregate). Keep its refusal explicit in the release list (R557). -/
private def conditionC5 : Condition := {
  id := "C5", kind := "node", cls := .work
  text := "Every node but release:v1 is green (the aggregate)"
  judge := .allNodes
  needs := #[], alias? := some "aggregate" }

/-- No edge of the map is `missing`. Keep its refusal explicit in the release list (R557). -/
private def conditionC6 : Condition := {
  id := "C6", kind := "cli", cls := .work
  text := "No edge of the map is `missing`"
  judge := .missingEdge
  needs := #[], alias? := some "X30" }

/-- The release judged is v1. Keep its refusal explicit in the release list (R557). -/
private def conditionX1 : Condition := {
  id := "X1", kind := "gate", cls := .work
  text := "The release judged is v1"
  judge := .selector
  needs := #[], alias? := none }

/-- An evidence packet is given. Keep its refusal explicit in the release list (R664). -/
private def conditionX2 : Condition := {
  id := "X2", kind := "gate", cls := .work
  text := "An evidence packet is given"
  judge := .gateKeys #["input_missing:--evidence"]
  needs := #[], alias? := none }

/-- A policy packet, --at and a well-formed policy/AUTHORITY.toml. Keep its refusal explicit in the release list (R664). -/
private def conditionX3 : Condition := {
  id := "X3", kind := "gate", cls := .work
  text := "A policy packet, --at and a well-formed policy/AUTHORITY.toml"
  judge := .gateKeys #["input_missing:--policy", "input_*:--at", "input_*:policy/AUTHORITY.toml"]
  needs := #[], alias? := none }

/-- The candidate tree can be hashed. Keep its refusal explicit in the release list (R603). -/
private def conditionX4 : Condition := {
  id := "X4", kind := "gate", cls := .work
  text := "The candidate tree can be hashed"
  judge := .gateKeys #["input_unreadable:tree"]
  needs := #[], alias? := none }

/-- The running checker's digests can be read. Keep its refusal explicit in the release list (R603). -/
private def conditionX5 : Condition := {
  id := "X5", kind := "gate", cls := .work
  text := "The running checker's digests can be read"
  judge := .gateKeys #["input_unreadable:checker"]
  needs := #[], alias? := none }

/-- policy/READ-COPY.toml is present and well-formed. Keep its refusal explicit in the release list (R610). -/
private def conditionX6 : Condition := {
  id := "X6", kind := "gate", cls := .work
  text := "policy/READ-COPY.toml is present and well-formed"
  judge := .gateKeys #["input_*:policy/READ-COPY.toml"]
  needs := #["X3"], alias? := none }

/-- The read copy defines the sign-off line of RELEASE-NOTES.md (name line typed). Keep its refusal explicit in the release list (R610 R647). -/
private def conditionX7 : Condition := {
  id := "X7", kind := "gate", cls := .act
  text := "The read copy defines the sign-off line of RELEASE-NOTES.md (name line typed)"
  judge := .gateKeys #["input_*:RELEASE-NOTES.md", "read_copy_undefined:RELEASE-NOTES.md"]
  needs := #["X2", "X6"], alias? := none }

/-- evidence/reads/book/LAUNCH.tsv is present in A-59's form. Keep its refusal explicit in the release list (R664). -/
private def conditionX8 : Condition := {
  id := "X8", kind := "gate", cls := .work
  text := "evidence/reads/book/LAUNCH.tsv is present in A-59's form"
  judge := .gateKeys #["input_*:evidence/reads/book/LAUNCH.tsv"]
  needs := #["X2", "X6"], alias? := none }

/-- The three whole-book reads are bound to the read copy, opus, astra and neon. Keep its refusal explicit in the release list (R754 R510). -/
private def conditionX9 : Condition := {
  id := "X9", kind := "gate", cls := .work
  text := "The three whole-book reads are bound to the read copy, opus, astra and neon"
  judge := .gateKeys #["red:wholebook:I"]
  needs := #["X2", "X6"], alias? := none }

/-- Launch and clearance rows pin today's READ-COPY.toml bytes. Keep its refusal explicit in the release list (R610). -/
private def conditionX10 : Condition := {
  id := "X10", kind := "gate", cls := .work
  text := "Launch and clearance rows pin today's READ-COPY.toml bytes"
  judge := .gateKeys #["read_copy_policy_changed:*"]
  needs := #["X8", "X11"], alias? := none }

/-- Every unit's clearance is bound to the read copy (units/CLEARANCE.toml). Keep its refusal explicit in the release list (R664). -/
private def conditionX11 : Condition := {
  id := "X11", kind := "gate", cls := .work
  text := "Every unit's clearance is bound to the read copy (units/CLEARANCE.toml)"
  judge := .gateKeys #["input_*:evidence/reads/units/CLEARANCE.toml", "incomplete:clearance", "stale:clearance"]
  needs := #["X2", "X6"], alias? := none }

/-- evidence/signoff/APPROVAL.toml binds the name line. Keep its refusal explicit in the release list (R647). -/
private def conditionX12 : Condition := {
  id := "X12", kind := "gate", cls := .act
  text := "evidence/signoff/APPROVAL.toml binds the name line"
  judge := .gateKeys #["input_*:evidence/signoff/APPROVAL.toml", "read_copy_undefined:evidence/signoff/APPROVAL.toml"]
  needs := #["X2", "X6"], alias? := none }

/-- policy/REGISTRY.toml is the registry the checker pins. Keep its refusal explicit in the release list (R647). -/
private def conditionX13 : Condition := {
  id := "X13", kind := "gate", cls := .work
  text := "policy/REGISTRY.toml is the registry the checker pins"
  judge := .gateKeys #["input_*:policy/REGISTRY.toml", "scope_differs:controls"]
  needs := #["X3"], alias? := none }

/-- The installed checker carries its registry pin. Keep its refusal explicit in the release list (R647). -/
private def conditionX14 : Condition := {
  id := "X14", kind := "gate", cls := .work
  text := "The installed checker carries its registry pin"
  judge := .gateKeys #["input_*:checker/chain/REGISTRY.sha256"]
  needs := #["X3"], alias? := none }

/-- policy/REGISTRY.tsv is the projection of REGISTRY.toml. Keep its refusal explicit in the release list (R603). -/
private def conditionX15 : Condition := {
  id := "X15", kind := "gate", cls := .work
  text := "policy/REGISTRY.tsv is the projection of REGISTRY.toml"
  judge := .gateKeys #["input_*:policy/REGISTRY.tsv", "registry_tsv_drift:*"]
  needs := #["X13"], alias? := none }

/-- evidence/process/p05/REVIEWED.tsv is readable. Keep its refusal explicit in the release list (R664). -/
private def conditionX16 : Condition := {
  id := "X16", kind := "gate", cls := .work
  text := "evidence/process/p05/REVIEWED.tsv is readable"
  judge := .gateKeys #["input_*:evidence/process/p05/REVIEWED.tsv"]
  needs := #["X2"], alias? := none }

/-- This run proved the controls (a controls report exists). Keep its refusal explicit in the release list (R664). -/
private def conditionX17 : Condition := {
  id := "X17", kind := "gate", cls := .work
  text := "This run proved the controls (a controls report exists)"
  judge := .gateKeys #["report_absent:controls"]
  needs := #[], alias? := none }

/-- The report is this checker's. Keep its refusal explicit in the release list (R664). -/
private def conditionX18 : Condition := {
  id := "X18", kind := "gate", cls := .work
  text := "The report is this checker's"
  judge := .gateKeys #["other_cut:controls"]
  needs := #["X17"], alias? := none }

/-- The report's registry digest is the policy registry's. Keep its refusal explicit in the release list (R647). -/
private def conditionX19 : Condition := {
  id := "X19", kind := "gate", cls := .work
  text := "The report's registry digest is the policy registry's"
  judge := .gateKeys #["registry_digest_mismatch:*"]
  needs := #["X13", "X17"], alias? := none }

/-- Every folded registry row is listed by its owner. Keep its refusal explicit in the release list (R664). -/
private def conditionX20 : Condition := {
  id := "X20", kind := "gate", cls := .work
  text := "Every folded registry row is listed by its owner"
  judge := .gateKeys #["fold_unbound:*"]
  needs := #["X13", "X17"], alias? := none }

/-- Every registry row has a valid disposition. Keep its refusal explicit in the release list (R647). -/
private def conditionX21 : Condition := {
  id := "X21", kind := "gate", cls := .work
  text := "Every registry row has a valid disposition"
  judge := .gateKeys #["disposition:*"]
  needs := #["X13", "X17"], alias? := none }

/-- Every demanded control is in the report. Keep its refusal explicit in the release list (R647). -/
private def conditionX22 : Condition := {
  id := "X22", kind := "gate", cls := .work
  text := "Every demanded control is in the report"
  judge := .gateKeys #["unregistered:*"]
  needs := #["X13", "X17"], alias? := none }

/-- Every control has an author and a review of its current bytes. Keep its refusal explicit in the release list (R765 R678). -/
private def conditionX23 : Condition := {
  id := "X23", kind := "gate", cls := .work
  text := "Every control has an author and a review of its current bytes"
  judge := .gateKeys #["unreviewed:*"]
  needs := #["X16", "X17"], alias? := none }

/-- Each review is by another family and PASS or FIXED. Keep its refusal explicit in the release list (R715 R748). -/
private def conditionX24 : Condition := {
  id := "X24", kind := "gate", cls := .work
  text := "Each review is by another family and PASS or FIXED"
  judge := .gateKeys #["review_not_independent:*", "review_not_passed:*"]
  needs := #["X16", "X17"], alias? := none }

/-- Every v1 and all control is PRESENT. Keep its refusal explicit in the release list (R557). -/
private def conditionX25 : Condition := {
  id := "X25", kind := "gate", cls := .work
  text := "Every v1 and all control is PRESENT"
  judge := .gateKeys #["absent:*"]
  needs := #["X17"], alias? := none }

/-- The call log reaches release_gate. Keep its refusal explicit in the release list (R664). -/
private def conditionX26 : Condition := {
  id := "X26", kind := "gate", cls := .work
  text := "The call log reaches release_gate"
  judge := .gateKeys #["controls_incomplete:*"]
  needs := #["X17"], alias? := none }

/-- Every PRESENT control's checks were called. Keep its refusal explicit in the release list (R664). -/
private def conditionX27 : Condition := {
  id := "X27", kind := "gate", cls := .work
  text := "Every PRESENT control's checks were called"
  judge := .gateKeys #["never_called:*"]
  needs := #["X17"], alias? := none }

/-- The engine judged book:I and wholebook:I. Keep its refusal explicit in the release list (R664). -/
private def conditionX28 : Condition := {
  id := "X28", kind := "gate", cls := .work
  text := "The engine judged book:I and wholebook:I"
  judge := .gateKeys #["report_absent:chain"]
  needs := #[], alias? := none }

/-- No edge missing (as the gate sees it). Keep its refusal explicit in the release list (R557). -/
private def conditionX30 : Condition := {
  id := "X30", kind := "gate", cls := .work
  text := "No edge missing (as the gate sees it)"
  judge := .gateKeys #["missing_edge:*"]
  needs := #[], alias? := some "C6" }

/-- The packets hold plain files only. Keep its refusal explicit in the release list (R664). -/
private def conditionX31 : Condition := {
  id := "X31", kind := "gate", cls := .work
  text := "The packets hold plain files only"
  judge := .gateKeys #["input_unreadable:evidence", "input_unreadable:evidence/*", "input_unreadable:policy", "input_unreadable:policy/*"]
  needs := #["X2", "X3"], alias? := none }

/-- The cut's MANIFEST.tsv is at the tree root. Keep its refusal explicit in the release list (R664). -/
private def conditionX32 : Condition := {
  id := "X32", kind := "gate", cls := .work
  text := "The cut's MANIFEST.tsv is at the tree root"
  judge := .gateKeys #["input_*:MANIFEST.tsv"]
  needs := #[], alias? := none }

/-- The private run's receipt is in the packet. Keep its refusal explicit in the release list (R664.8). -/
private def conditionX33 : Condition := {
  id := "X33", kind := "gate", cls := .after
  text := "The private run's receipt is in the packet"
  judge := .gateKeys #["input_*:evidence/release/PRIVATE-RUN.toml"]
  needs := #["X2"], alias? := none }

/-- The receipt is not authorizing, lists every non-release edge and all pass. Keep its refusal explicit in the release list (R664.8). -/
private def conditionX34 : Condition := {
  id := "X34", kind := "gate", cls := .after
  text := "The receipt is not authorizing, lists every non-release edge and all pass"
  judge := .gateKeys #["red:private_run"]
  needs := #["X33"], alias? := none }

/-- The receipt is this checker's and this cut's. Keep its refusal explicit in the release list (R664.8). -/
private def conditionX35 : Condition := {
  id := "X35", kind := "gate", cls := .after
  text := "The receipt is this checker's and this cut's"
  judge := .gateKeys #["other_cut:private_run"]
  needs := #["X33"], alias? := none }

/-- The decision payload is in the packet. Keep its refusal explicit in the release list (R664.8). -/
private def conditionX36 : Condition := {
  id := "X36", kind := "gate", cls := .after
  text := "The decision payload is in the packet"
  judge := .gateKeys #["input_*:evidence/release/DECISION.toml"]
  needs := #["X2"], alias? := none }

/-- The decision is this checker's and this tree's. Keep its refusal explicit in the release list (R664.8). -/
private def conditionX37 : Condition := {
  id := "X37", kind := "gate", cls := .after
  text := "The decision is this checker's and this tree's"
  judge := .gateKeys #["non_v1_evaluator:*", "other_target:decision"]
  needs := #["X36"], alias? := none }

/-- The decision's controls and chain digests are this run's. Keep its refusal explicit in the release list (R664.8). -/
private def conditionX38 : Condition := {
  id := "X38", kind := "gate", cls := .after
  text := "The decision's controls and chain digests are this run's"
  judge := .gateKeys #["decision_binding:*"]
  needs := #["X36", "X17"], alias? := none }

/-- Nothing in the packets moved after the decision. Keep its refusal explicit in the release list (R664.8). -/
private def conditionX39 : Condition := {
  id := "X39", kind := "gate", cls := .after
  text := "Nothing in the packets moved after the decision"
  judge := .gateKeys #["decision_inputs:*", "stale:decision:*"]
  needs := #["X36"], alias? := none }

/-- The owner's word is in the packet. Keep its refusal explicit in the release list (R664.11). -/
private def conditionX40 : Condition := {
  id := "X40", kind := "gate", cls := .after
  text := "The owner's word is in the packet"
  judge := .gateKeys #["input_*:evidence/release/OWNER-WORD.toml"]
  needs := #["X2"], alias? := none }

/-- The word is not pending or a placeholder. Keep its refusal explicit in the release list (R664.11). -/
private def conditionX41 : Condition := {
  id := "X41", kind := "gate", cls := .after
  text := "The word is not pending or a placeholder"
  judge := .gateKeys #["pending:owner_word", "placeholder:owner_word"]
  needs := #["X40"], alias? := none }

/-- AUTHORITY.toml grants release:v1 to his ruling at --at. Keep its refusal explicit in the release list (R664.11). -/
private def conditionX42 : Condition := {
  id := "X42", kind := "gate", cls := .after
  text := "AUTHORITY.toml grants release:v1 to his ruling at --at"
  judge := .gateKeys #["ungranted:owner_word"]
  needs := #["X40", "X3"], alias? := none }

/-- The word names this tree, these controls and this decision. Keep its refusal explicit in the release list (R664.11). -/
private def conditionX43 : Condition := {
  id := "X43", kind := "gate", cls := .after
  text := "The word names this tree, these controls and this decision"
  judge := .gateKeys #["tree_mismatch:owner_word", "controls_mismatch:owner_word", "decision_word_mismatch:decision"]
  needs := #["X40", "X36"], alias? := none }

/-- Time order: proved <= given <= --at. Keep its refusal explicit in the release list (R664.11). -/
private def conditionX44 : Condition := {
  id := "X44", kind := "gate", cls := .after
  text := "Time order: proved <= given <= --at"
  judge := .gateKeys #["after_acceptance:controls", "decision_time:decision"]
  needs := #["X40", "X36"], alias? := none }

/-- B-04 and B-06 read the one owner word (no lower-case owner-word.toml). Keep its refusal explicit in the release list (R664.11). -/
private def conditionX45 : Condition := {
  id := "X45", kind := "edge", cls := .work
  text := "B-04 and B-06 read the one owner word (no lower-case owner-word.toml)"
  judge := .edgeKeys #["tag_path", "tag_name"] #["input_*:evidence/release/owner-word.toml"]
  needs := #[], alias? := none }

/-- Under each Euclid sentence the Lean cites what Heath's brackets cite. Keep its refusal explicit in the release list (R664.20). -/
private def conditionE1 : Condition := {
  id := "E1", kind := "node", cls := .work
  text := "Under each Euclid sentence the Lean cites what Heath's brackets cite"
  judge := .checks #["proof_citations"]
  needs := #[], alias? := none }

/-- Foundations, statements and proofs: lock, frozen statements, kernel, no Def II, fidelity. Keep its refusal explicit in the release list (R251 R169). -/
private def conditionE2 : Condition := {
  id := "E2", kind := "node", cls := .work
  text := "Foundations, statements and proofs: lock, frozen statements, kernel, no Def II, fidelity"
  judge := .checks #["foundations_lock", "prove_release_i", "prove_kernel", "proof_no_def_ii", "agree_fidelity"]
  needs := #[], alias? := none }

/-- Heath's transcription is exact. Keep its refusal explicit in the release list (R603). -/
private def conditionE3 : Condition := {
  id := "E3", kind := "node", cls := .work
  text := "Heath's transcription is exact"
  judge := .checks #["heath_transcription"]
  needs := #[], alias? := none }

/-- facts.json is a fresh build of the Lean. Keep its refusal explicit in the release list (R604). -/
private def conditionE4 : Condition := {
  id := "E4", kind := "node", cls := .work
  text := "facts.json is a fresh build of the Lean"
  judge := .checks #["facts_global", "facts_match"]
  needs := #[], alias? := none }

/-- Records: stamps fresh, passages, unused names, lengths, routes, overlaps, direct use. Keep its refusal explicit in the release list (R622). -/
private def conditionE5 : Condition := {
  id := "E5", kind := "node", cls := .work
  text := "Records: stamps fresh, passages, unused names, lengths, routes, overlaps, direct use"
  judge := .checks #["record_stamps", "record_carried", "record_unused", "proof_length", "record_route", "overlaps_record", "direct_use_record"]
  needs := #[], alias? := none }

/-- Views: pages, index, graph, commentary names and quotations, figures, links, units. Keep its refusal explicit in the release list (R510). -/
private def conditionE6 : Condition := {
  id := "E6", kind := "node", cls := .work
  text := "Views: pages, index, graph, commentary names and quotations, figures, links, units"
  judge := .checks #["page_render", "page_names", "direct_use_prose", "page_commit_plain", "page_figures", "agree_links", "agree_units", "index_render", "counts_render", "graph_render", "commentary_names", "commentary_quotations", "figures_source"]
  needs := #[], alias? := none }

/-- Certificate: rendered from facts, assertions, axiom inventory = the lock. Keep its refusal explicit in the release list (R145). -/
private def conditionE7 : Condition := {
  id := "E7", kind := "node", cls := .work
  text := "Certificate: rendered from facts, assertions, axiom inventory = the lock"
  judge := .checks #["certificate_render", "certificate_assertions", "certificate_axioms"]
  needs := #[], alias? := none }

/-- AXIOMS.md: the System E inventory, glosses and Postulate 2 claims. Keep its refusal explicit in the release list (R304 R079). -/
private def conditionE8 : Condition := {
  id := "E8", kind := "node", cls := .work
  text := "AXIOMS.md: the System E inventory, glosses and Postulate 2 claims"
  judge := .checks #["axioms_doc_check", "axioms_doc_system_e", "postulate2_claim"]
  needs := #[], alias? := none }

/-- Book I whole: imports, completeness, superposition scope, voiding, companions, overlaps, lint, Book Zero audit. Keep its refusal explicit in the release list (R710 R557). -/
private def conditionE9 : Condition := {
  id := "E9", kind := "node", cls := .work
  text := "Book I whole: imports, completeness, superposition scope, voiding, companions, overlaps, lint, Book Zero audit"
  judge := .checks #["book_i_imports", "book_complete", "superposition_scope", "reads_voiding", "companions_check", "overlaps_audit", "lint_suite", "bookzero_read"]
  needs := #[], alias? := none }

/-- Unit reads: both families CLEAR on current bytes, independent, scored, folders complete, exceptions bound. Keep its refusal explicit in the release list (R628 R765). -/
private def conditionE10 : Condition := {
  id := "E10", kind := "node", cls := .work
  text := "Unit reads: both families CLEAR on current bytes, independent, scored, folders complete, exceptions bound"
  judge := .checks #["unit_clear", "read_binding", "read_independence", "read_score", "finding_closure", "finding_dispositions", "departure_charges", "exceptions_bound", "read_normalization", "reads_bound_*", "read_gate_*", "readfolder_complete", "readfolder_book_complete"]
  needs := #[], alias? := none }

/-- Rubric: authorized cases agree; launches use approved rubric and prompts. Keep its refusal explicit in the release list (R621 R703). -/
private def conditionE11 : Condition := {
  id := "E11", kind := "node", cls := .work
  text := "Rubric: authorized cases agree; launches use approved rubric and prompts"
  judge := .checks #["rubric_cases", "rubric_authority"]
  needs := #[], alias? := none }

/-- Whole-book reads: order after clearance, score >= 94 each, gaps, splits, dispositions. Keep its refusal explicit in the release list (R754 R510). -/
private def conditionE12 : Condition := {
  id := "E12", kind := "node", cls := .work
  text := "Whole-book reads: order after clearance, score >= 94 each, gaps, splits, dispositions"
  judge := .checks #["reads_splits", "book_read_order", "book_score", "consensus_gaps", "book_score_gaps", "findings_dispositions"]
  needs := #[], alias? := none }

/-- The cut: source pin, run lines, cutover commit. Keep its refusal explicit in the release list (R631). -/
private def conditionE13 : Condition := {
  id := "E13", kind := "node", cls := .work
  text := "The cut: source pin, run lines, cutover commit"
  judge := .checks #["cut_source_pin", "cut_run_lines", "cutover_commit"]
  needs := #[], alias? := none }

/-- Process: commitments, record lag, board lag, five-whys guards, heartbeat. Keep its refusal explicit in the release list (R694). -/
private def conditionE14 : Condition := {
  id := "E14", kind := "node", cls := .bookII
  text := "Process: commitments, record lag, board lag, five-whys guards, heartbeat"
  judge := .checks #["commitments", "record_lag", "board_lag", "fivewhys_guards", "heartbeat"]
  needs := #[], alias? := none }

/-- Control bytes independently reviewed (P05). Keep its refusal explicit in the release list (R678 R765). -/
private def conditionE15 : Condition := {
  id := "E15", kind := "node", cls := .work
  text := "Control bytes independently reviewed (P05)"
  judge := .checks #["review_gate"]
  needs := #[], alias? := none }

/-- Nothing private leaves (P06 leak guard). Keep its refusal explicit in the release list (R584). -/
private def conditionE16 : Condition := {
  id := "E16", kind := "node", cls := .bookII
  text := "Nothing private leaves (P06 leak guard)"
  judge := .checks #["leak_guard"]
  needs := #[], alias? := none }

/-- Every standing ledger requirement covered (P08). Keep its refusal explicit in the release list (R694.3). -/
private def conditionE17 : Condition := {
  id := "E17", kind := "node", cls := .bookII
  text := "Every standing ledger requirement covered (P08)"
  judge := .checks #["ledger_coverage"]
  needs := #[], alias? := none }

/-- Protected reads (C-103). Keep its refusal explicit in the release list (R664). -/
private def conditionE18 : Condition := {
  id := "E18", kind := "node", cls := .bookII
  text := "Protected reads (C-103)"
  judge := .checks #["protected_reads"]
  needs := #[], alias? := none }

/-- Change impact and five-whys release guards (B-46 B-113). Keep its refusal explicit in the release list (R488). -/
private def conditionE19 : Condition := {
  id := "E19", kind := "node", cls := .bookII
  text := "Change impact and five-whys release guards (B-46 B-113)"
  judge := .checks #["change_impact", "fivewhys_release_guards"]
  needs := #[], alias? := none }

/-- No step passes its time bound. Keep its refusal explicit in the release list (R557). -/
private def conditionE20 : Condition := {
  id := "E20", kind := "node", cls := .work
  text := "No step passes its time bound"
  judge := .timeout
  needs := #[], alias? := some "C4" }

/-- The formal model's lock, edition digest and GREEN verdict bind the cut (E22). Keep its refusal explicit in the release list (R789.1). -/
private def conditionE21 : Condition := {
  id := "E21", kind := "node", cls := .work
  text := "The formal model's lock, edition digest and GREEN verdict bind the cut (E22)"
  judge := .checks #["model_check"]
  needs := #[], alias? := none }

/-- Release issues closed (B-03). Keep its refusal explicit in the release list (R238). -/
private def conditionD1 : Condition := {
  id := "D1", kind := "edge", cls := .work
  text := "Release issues closed (B-03)"
  judge := .edgeIds #["release_issues"]
  needs := #[], alias? := none }

/-- Tag name (B-06). Keep its refusal explicit in the release list (R237 R664.11). -/
private def conditionD2 : Condition := {
  id := "D2", kind := "edge", cls := .after
  text := "Tag name (B-06)"
  judge := .edgeIds #["tag_name"]
  needs := #[], alias? := none }

/-- Tag path: request, writer, tree, authority, fresh ruleset export (B-04). Keep its refusal explicit in the release list (R613.2). -/
private def conditionD3 : Condition := {
  id := "D3", kind := "edge", cls := .after
  text := "Tag path: request, writer, tree, authority, fresh ruleset export (B-04)"
  judge := .edgeIds #["tag_path"]
  needs := #[], alias? := none }

/-- Tag, main and private rulesets (B-05 B-24 B-95). Keep its refusal explicit in the release list (R613.2). -/
private def conditionD4 : Condition := {
  id := "D4", kind := "edge", cls := .act
  text := "Tag, main and private rulesets (B-05 B-24 B-95)"
  judge := .edgeIds #["tag_ruleset", "main_ruleset", "private_ruleset"]
  needs := #[], alias? := none }

/-- Cutover tags, author, batch D acts (B-21 B-20 B-27). Keep its refusal explicit in the release list (R631). -/
private def conditionD5 : Condition := {
  id := "D5", kind := "edge", cls := .act
  text := "Cutover tags, author, batch D acts (B-21 B-20 B-27)"
  judge := .edgeIds #["cutover_tags", "cutover_author", "batch_d_acts"]
  needs := #[], alias? := none }

/-- The line switched (B-19). Keep its refusal explicit in the release list (R664). -/
private def conditionD6 : Condition := {
  id := "D6", kind := "edge", cls := .act
  text := "The line switched (B-19)"
  judge := .edgeIds #["line_switched"]
  needs := #[], alias? := none }

/-- Owner sign-off binds every page, read packet and cut (B-08). Keep its refusal explicit in the release list (R647). -/
private def conditionD7 : Condition := {
  id := "D7", kind := "edge", cls := .act
  text := "Owner sign-off binds every page, read packet and cut (B-08)"
  judge := .edgeIds #["owner_signoff"]
  needs := #[], alias? := none }

/-- Sign-off name only on its approved line (B-09). Keep its refusal explicit in the release list (R511 R647). -/
private def conditionD8 : Condition := {
  id := "D8", kind := "edge", cls := .act
  text := "Sign-off name only on its approved line (B-09)"
  judge := .edgeIds #["signoff_name"]
  needs := #[], alias? := none }

/-- Dated deferrals keep scope, owner and expiry (B-40). Keep its refusal explicit in the release list (R664.14). -/
private def conditionD9 : Condition := {
  id := "D9", kind := "edge", cls := .work
  text := "Dated deferrals keep scope, owner and expiry (B-40)"
  judge := .edgeIds #["deferrals"]
  needs := #[], alias? := none }

/-- Engine semantics, repair red-green, release steps (B-45 B-108 C-29). Keep its refusal explicit in the release list (R664). -/
private def conditionD10 : Condition := {
  id := "D10", kind := "edge", cls := .bookII
  text := "Engine semantics, repair red-green, release steps (B-45 B-108 C-29)"
  judge := .edgeIds #["engine_semantics", "repair_red_green", "release_steps"]
  needs := #[], alias? := none }

/-- Required public documents (A-39). Keep its refusal explicit in the release list (R079.2 R771.9). -/
private def conditionD11 : Condition := {
  id := "D11", kind := "edge", cls := .work
  text := "Required public documents (A-39)"
  judge := .edgeIds #["required_docs"]
  needs := #[], alias? := none }

/-- Public whole-book claims rest on the gate reads (A-69). Keep its refusal explicit in the release list (R664). -/
private def conditionD12 : Condition := {
  id := "D12", kind := "edge", cls := .work
  text := "Public whole-book claims rest on the gate reads (A-69)"
  judge := .edgeIds #["whole_book_claims"]
  needs := #[], alias? := none }

/-- Public cut: include list, no private words (X06). Keep its refusal explicit in the release list (R664). -/
private def conditionD13 : Condition := {
  id := "D13", kind := "edge", cls := .work
  text := "Public cut: include list, no private words (X06)"
  judge := .edgeIds #["public_words"]
  needs := #[], alias? := none }

/-- Every public write binds to an owner act (C-101). Keep its refusal explicit in the release list (R664). -/
private def conditionD14 : Condition := {
  id := "D14", kind := "edge", cls := .work
  text := "Every public write binds to an owner act (C-101)"
  judge := .edgeIds #["public_write_authority"]
  needs := #[], alias? := none }

/-- Each landing branch reviewed on merged content (B-88). Keep its refusal explicit in the release list (R664). -/
private def conditionD15 : Condition := {
  id := "D15", kind := "edge", cls := .bookII
  text := "Each landing branch reviewed on merged content (B-88)"
  judge := .edgeIds #["branch_review"]
  needs := #[], alias? := none }

/-- Security reviews of the current bytes (B-89). Keep its refusal explicit in the release list (R664). -/
private def conditionD16 : Condition := {
  id := "D16", kind := "edge", cls := .work
  text := "Security reviews of the current bytes (B-89)"
  judge := .edgeIds #["security_review"]
  needs := #[], alias? := none }

/-- Publication exposes no private history (B-22). Keep its refusal explicit in the release list (R664). -/
private def conditionD17 : Condition := {
  id := "D17", kind := "edge", cls := .work
  text := "Publication exposes no private history (B-22)"
  judge := .edgeIds #["no_private_history"]
  needs := #[], alias? := none }

/-- The release list, in its stable 88-row order (R771.7); C5 is the node aggregate. -/
def conditions : Array Condition := #[
  conditionC1,
  conditionC2,
  conditionC3,
  conditionC4,
  conditionC5,
  conditionC6,
  conditionX1,
  conditionX2,
  conditionX3,
  conditionX4,
  conditionX5,
  conditionX6,
  conditionX7,
  conditionX8,
  conditionX9,
  conditionX10,
  conditionX11,
  conditionX12,
  conditionX13,
  conditionX14,
  conditionX15,
  conditionX16,
  conditionX17,
  conditionX18,
  conditionX19,
  conditionX20,
  conditionX21,
  conditionX22,
  conditionX23,
  conditionX24,
  conditionX25,
  conditionX26,
  conditionX27,
  conditionX28,
  conditionX30,
  conditionX31,
  conditionX32,
  conditionX33,
  conditionX34,
  conditionX35,
  conditionX36,
  conditionX37,
  conditionX38,
  conditionX39,
  conditionX40,
  conditionX41,
  conditionX42,
  conditionX43,
  conditionX44,
  conditionX45,
  conditionE1,
  conditionE2,
  conditionE3,
  conditionE4,
  conditionE5,
  conditionE6,
  conditionE7,
  conditionE8,
  conditionE9,
  conditionE10,
  conditionE11,
  conditionE12,
  conditionE13,
  conditionE14,
  conditionE15,
  conditionE16,
  conditionE17,
  conditionE18,
  conditionE19,
  conditionE20,
  conditionE21,
  conditionD1,
  conditionD2,
  conditionD3,
  conditionD4,
  conditionD5,
  conditionD6,
  conditionD7,
  conditionD8,
  conditionD9,
  conditionD10,
  conditionD11,
  conditionD12,
  conditionD13,
  conditionD14,
  conditionD15,
  conditionD16,
  conditionD17
]

/-- Facts from one ChainReport, plus only the selector and an optional pre-evaluation error. -/
structure RunFacts where
  badInput? : Option (BadInputClass × String) := none
  selector : String := "v1"
  edges : Array ConcreteEdge := #[]
  results : Std.HashMap String EdgeResult := {}
  nodes : Array NodeStatus := #[]
  deriving Inhabited

/-- Copy the report once; the judge never reevaluates an edge. -/
def RunFacts.ofChainReport (rep : ChainReport) (selector : String := "v1") : RunFacts :=
  { selector, edges := rep.edges, results := rep.edgeResults, nodes := rep.nodes }

/-- A colour, reason and exact evidence keys for one row. GREEN also carries a reason. -/
structure Verdict where
  id : String
  cls : ConditionClass
  green : Bool
  reason : String
  evidence : Array String := #[]
  deriving Repr, Inhabited

/-- Only a trailing star is a suffix wildcard; input_* expands the four input causes. -/
def patternMatches (pat key : String) : Bool :=
  let suffixMatch := fun (p : String) =>
    if p.endsWith "*" then key.startsWith (String.ofList p.toList.dropLast) else key == p
  if pat.startsWith "input_*:" then
    let tail := String.ofList (pat.toList.drop 8)
    #["input_missing:", "input_malformed:", "input_unreadable:", "input_empty:"].any
      (fun p => suffixMatch (p ++ tail))
  else suffixMatch pat

/-- Exact endings beat suffix wildcards; then more literal characters wins, then literal cause over `input_*`. -/
def patternSpecificity (pat : String) : Nat :=
  let literal := (pat.toList.filter (· != '*')).length
  (if pat.endsWith "*" then 0 else 10000) + 2 * literal + (if pat.startsWith "input_*:" then 0 else 1)

/-- C5 owns repeated node reds; X9 and X34's exact keys override it. Timeouts use C4, then its alias. -/
def gatePatterns (c : Condition) : Array String :=
  match c.judge with
  | .gateKeys ps => ps
  | .allNodes => #["red:*"]
  | .timeout => if c.id == "C4" then #["timeout:*"] else #[]
  | _ => #[]

/-- All equally best owners, so an ambiguous future table fails closed as UNCLASSIFIED. -/
def gateOwners (cs : Array Condition) (key : String) : Array String := Id.run do
  let mut best : Option Nat := none
  let mut owners : Array String := #[]
  for c in cs do
    for p in gatePatterns c do
      if patternMatches p key then
        let score := patternSpecificity p
        if best.isNone || score > best.getD 0 then
          best := some score
          owners := #[c.id]
        else if best == some score && !owners.contains c.id then
          owners := owners.push c.id
  return owners

private def resultEvidence (e : ConcreteEdge) (r? : Option EdgeResult) : Array (String × String) :=
  match r? with
  | some .pass => #[]
  | some (.fail fs) =>
    if fs.isEmpty then #[(e.key, s!"{e.key}: failed")]
    else fs.map (fun f => (e.key, s!"{e.key} [{f.key}]: {f.msg}"))
  | some (.timeout step msg) => #[(e.key, s!"{e.key} [timeout:{step}]: {msg}")]
  | some .missing => #[(e.key, s!"{e.key}: missing")]
  | none => #[(e.key, s!"{e.key}: {if e.status == .missing then "missing" else "not evaluated"}")]

private def appendUniqueEv (base extra : Array (String × String)) : Array (String × String) :=
  extra.foldl (fun acc x => if acc.contains x then acc else acc.push x) base

private def gateNotRunReason? (f : RunFacts) : Option (String × String) := Id.run do
  let gates := f.edges.filter (·.id == "release_gate")
  if gates.isEmpty then
    return some ("release_gate", "not judged: release_gate: no edge evaluated")
  for e in gates do
    if e.status == .missing then
      return some (e.key, s!"not judged: {e.key}: missing")
    match f.results[e.key]? with
    | some .pass => pure ()
    | some (.fail fs) =>
      if fs.isEmpty then
        return some (e.key, s!"not judged: {e.key}: failed without findings")
      if let some step := (EdgeResult.fail fs).timeoutStep? then
        return some (e.key, s!"not judged: {e.key} [timeout:{step}]: timed out")
    | some (.timeout step msg) =>
      return some (e.key, s!"not judged: {e.key} [timeout:{step}]: {msg}")
    | some .missing =>
      return some (e.key, s!"not judged: {e.key}: missing")
    | none =>
      return some (e.key, s!"not judged: {e.key}: not evaluated")
  return none

/-- X10 has branch prerequisites finer than the published row-level `needs` table.
    Keep the table identical to CONDITIONS.tsv, but do not mark a gate row GREEN
    when an earlier X10 finding caused X10 to skip that row's check. -/
private def skipsGateCondition (id : String) (x : Finding) : Bool := Id.run do
  let has := fun p => patternMatches p x.key
  let lateName := x.msg ==
      "RELEASE-NOTES.md: sign-off line still holds placeholder text at release" ||
    x.msg.startsWith
      "RELEASE-NOTES.md: the signed name's NFC SHA-256 differs from evidence/signoff/APPROVAL.toml name_sha256 "
  let readCopyFailed := has "input_*:RELEASE-NOTES.md" ||
    (x.key == "read_copy_undefined:RELEASE-NOTES.md" && !lateName)
  let lateApproval := x.msg ==
    "evidence/signoff/APPROVAL.toml: at-act sign-off line definition (path/prefix/suffix) differs from policy/READ-COPY.toml"
  let approvalFailed := has "input_*:evidence/signoff/APPROVAL.toml" ||
    (x.key == "read_copy_undefined:evidence/signoff/APPROVAL.toml" && !lateApproval)
  let checkerFailed := x.key == "input_unreadable:checker"
  let pinRootFailed := checkerFailed &&
    x.msg == "cannot locate installed checker root from IO.appPath"
  let excludedAuth := x.key == "input_unreadable:evidence/release/DECISION.toml" ||
    x.key == "input_unreadable:evidence/release/OWNER-WORD.toml"
  let inventoryFailed := x.key == "input_missing:--evidence" || x.key == "input_missing:--policy" ||
    x.key == "input_unreadable:evidence" || x.key == "input_unreadable:policy" ||
    ((has "input_unreadable:evidence/*" || has "input_unreadable:policy/*") &&
      ((!excludedAuth && x.msg.startsWith "cannot read ") ||
        x.msg.startsWith "cannot stat " ||
        x.msg.startsWith "symlink or special file refused:"))
  let controlsFailed := x.key == "report_absent:controls" || has "controls_incomplete:*"
  let chainAbsent := x.key == "report_absent:chain" &&
    !x.msg.startsWith "chain report holds no outcome for "
  let badRowDisp := has "disposition:*" &&
    (x.msg.endsWith " row has no v1_disposition" ||
      (x.msg.splitOn ": unknown v1_disposition '").length > 1)
  match id with
  | "X7" => return approvalFailed
  | "X8" | "X10" | "X11" | "X12" => return readCopyFailed
  | "X9" => return readCopyFailed ||
      (has "input_*:evidence/reads/book/LAUNCH.tsv" &&
        !x.msg.startsWith "evidence/reads/book/LAUNCH.tsv: missing or invalid read_copy_policy_sha256 ")
  | "X13" => return has "input_*:checker/chain/REGISTRY.sha256" || pinRootFailed
  | "X14" => return has "input_*:policy/REGISTRY.toml" || pinRootFailed
  | "X18" => return checkerFailed
  | "X20" => return badRowDisp || (has "disposition:*" &&
      (x.msg.splitOn ": folded row has invalid fold_class '").length > 1)
  | "X21" => return (has "fold_unbound:*" &&
      x.msg.endsWith ": folded row names no fold_into owner") ||
      (has "input_*:evidence/process/p05/REVIEWED.tsv") ||
      x.key == "input_missing:--evidence" || x.key == "input_unreadable:evidence"
  | "X22" => return badRowDisp
  | "X24" => return has "unreviewed:*"
  | "X27" => return has "controls_incomplete:*"
  | "X30" => return chainAbsent
  | "X35" => return checkerFailed || has "input_*:MANIFEST.tsv"
  | "X37" => return checkerFailed || x.key == "input_unreadable:tree"
  | "X38" => return controlsFailed || chainAbsent || inventoryFailed
  | "X39" => return inventoryFailed
  | "X43" => return controlsFailed || x.key == "input_unreadable:tree"
  | "X44" => return has "input_*:--at"
  | _ => return false

def _root_.V1.Release.Conditions.gateConditionSkipped (id : String) (x : Finding) : Bool :=
  skipsGateCondition id x

private def directEvidence (c : Condition) (f : RunFacts) (gate : Array (String × Finding)) :
    Array (String × String) := Id.run do
  let mut out := (gate.filter (·.1 == c.id)).map (fun (_, x) => (x.key, s!"{x.key}: {x.msg}"))
  match c.judge with
  | .badInput _ => pure ()
  | .selector =>
    if f.selector != "v1" then out := appendUniqueEv out #[("release", s!"release selector {f.selector}, expected v1")]
  | .allNodes =>
    for id in #["book:I", "wholebook:I"] do
      if !(f.nodes.any (·.node == id)) then
        out := appendUniqueEv out #[(id, s!"not judged: no node outcome for {id}")]
    let nonRel := f.nodes.filter (·.node != "release:v1")
    if nonRel.isEmpty then
      out := appendUniqueEv out #[("C5", "not judged: C5: no non-release nodes evaluated")]
    else
      for n in nonRel do
        if !n.isGreen then
          out := appendUniqueEv out #[(n.node, s!"{n.node}: {n.cause?.getD "not green"}")]
  | .missingEdge =>
    if f.edges.isEmpty then
      out := appendUniqueEv out #[("edges", "not judged: no edges evaluated")]
    for e in f.edges do
      if e.status == .missing || f.results[e.key]? == some .missing then
        out := appendUniqueEv out #[(e.key, s!"{e.key}: missing")]
      else if (f.results[e.key]?).isNone then
        out := appendUniqueEv out #[(e.key, s!"{e.key}: not evaluated")]
  | .timeout =>
    if f.edges.isEmpty then
      out := appendUniqueEv out #[("edges", "not judged: no edges evaluated")]
    for e in f.edges do
      match f.results[e.key]? with
      | some (.timeout step msg) =>
        out := appendUniqueEv out #[(e.key, s!"{e.key} [timeout:{step}]: {msg}")]
      | some (.fail fs) =>
        if e.id != "release_gate" then
          for x in fs do
            if x.key.startsWith "timeout:" then
              out := appendUniqueEv out #[(e.key, s!"{e.key} [{x.key}]: {x.msg}")]
      | _ => pure ()
  | .checks names =>
    for n in names do
      let es := f.edges.filter (fun e => e.toNode != "release:v1" && patternMatches n e.check)
      if es.isEmpty then out := appendUniqueEv out #[(n, s!"{n}: no matching check evaluated")]
      for e in es do out := appendUniqueEv out (resultEvidence e f.results[e.key]?)
  | .edgeIds ids =>
    for id in ids do
      let es := f.edges.filter (·.id == id)
      if es.isEmpty then out := appendUniqueEv out #[(id, s!"{id}: no edge evaluated")]
      for e in es do out := appendUniqueEv out (resultEvidence e f.results[e.key]?)
  | .edgeKeys ids pats =>
    for id in ids do
      let es := f.edges.filter (·.id == id)
      if es.isEmpty then
        out := appendUniqueEv out #[(id, s!"not judged: {id}: no edge evaluated")]
      for e in es do
        if e.status == .missing then
          out := appendUniqueEv out #[(e.key, s!"not judged: {e.key}: missing")]
        else
          match f.results[e.key]? with
          | some .pass => pure ()
          | some (.fail fs) =>
            if fs.isEmpty then
              out := appendUniqueEv out #[(e.key, s!"not judged: {e.key}: failed without findings")]
            else if let some step := (EdgeResult.fail fs).timeoutStep? then
              out := appendUniqueEv out #[(e.key, s!"not judged: {e.key} [timeout:{step}]: timed out")]
            else
              for x in fs do
                if pats.any (patternMatches · x.key) then
                  out := appendUniqueEv out #[(e.key, s!"{e.key} [{x.key}]: {x.msg}")]
          | some (.timeout step msg) =>
            out := appendUniqueEv out #[(e.key, s!"not judged: {e.key} [timeout:{step}]: {msg}")]
          | some .missing =>
            out := appendUniqueEv out #[(e.key, s!"not judged: {e.key}: missing")]
          | none =>
            out := appendUniqueEv out #[(e.key, s!"not judged: {e.key}: not evaluated")]
  | .gateKeys _ => pure ()
  return out

/-- Transitive prerequisite ids, bounded by the finite table; also terminates on a malformed cycle. -/
def neededIds (cs : Array Condition) (c : Condition) : Array String := Id.run do
  let mut ns := c.needs
  for _ in [:cs.size] do
    let mut changed := false
    for d in cs do
      if ns.contains d.id then
        for n in d.needs do
          if !ns.contains n then
            ns := ns.push n
            changed := true
    if !changed then break
  return ns

/-- Judge all rows from one run. Each gate finding has exactly one most-specific owner or is unclassified.
    Missing prerequisites or an unrun release gate propagate honestly, rather than pretending a skipped check passed (R557). -/
def judgeAll (cs : Array Condition) (f : RunFacts) : Array Verdict × Array Finding := Id.run do
  if let some (cls, msg) := f.badInput? then
    let id := match cls with | .map => "C1" | .controls => "C2" | .input => "C3"
    return (cs.map (fun c => {
      id := c.id, cls := c.cls, green := false,
      reason := if c.judge == .badInput cls then msg else s!"not judged: {id}: {msg}", evidence := #[id] }), #[])
  let mut gate : Array (String × Finding) := #[]
  let mut unknown : Array Finding := #[]
  for e in f.edges do
    if e.id == "release_gate" then
      if let some (.fail fs) := f.results[e.key]? then
        for x in fs do
          let owners := gateOwners cs x.key
          if owners.size == 1 then gate := gate.push (owners[0]!, x)
          else unknown := unknown.push x
  let gateNotRun? := gateNotRunReason? f
  let direct0 : Array (Array (String × String)) := cs.map (fun c => directEvidence c f gate)
  -- C6 and X30 are two views of one missing edge. C4/E20 already read the same timeouts.
  let direct : Array (Array (String × String)) := cs.mapIdx fun i (c : Condition) =>
    let own := direct0[i]!
    match c.alias? with
    | some a =>
      match cs.findIdx? (fun (d : Condition) => d.id == a) with
      | some j => appendUniqueEv own direct0[j]!
      | none => own
    | none => own
  let reds : Array (String × Bool) := cs.mapIdx (fun i c => (c.id, !direct[i]!.isEmpty))
  let verdicts : Array Verdict := cs.mapIdx fun i c => Id.run do
    let deps := neededIds cs c
    let blocked : Array Condition := cs.filter (fun d => deps.contains d.id && reds.any (fun (id, red) => id == d.id && red))
    let mut ev : Array (String × String) := direct[i]!
    for d in blocked do
      if let some j := cs.findIdx? (·.id == d.id) then ev := appendUniqueEv ev direct[j]!
    if ev.isEmpty then
      if let .gateKeys _ := c.judge then
        if let some nr := gateNotRun? then
          ev := #[nr]
        else
          for (_, x) in gate do
            if skipsGateCondition c.id x then
              ev := appendUniqueEv ev #[(x.key, s!"not judged: {x.key}: {x.msg}")]
    let green := ev.isEmpty
    let detail := String.intercalate "; " (ev.map (·.2)).toList
    let reason := if !blocked.isEmpty then
        s!"not judged: needs {String.intercalate " " (blocked.map (·.id)).toList}: {detail}"
      else if green then "passed" else detail
    return { id := c.id, cls := c.cls, green, reason, evidence := ev.map (·.1) : Verdict }
  return (verdicts, unknown)

/-- R482: every map edge has exactly one D owner into release or E owner below it; all named selectors exist. -/
def coverage (cs : Array Condition) (specs : Array EdgeSpec) : Array String := Id.run do
  let mut errors : Array String := #[]
  if !(specs.any (fun e => e.id == "release_gate" && e.toPat == "release:v1")) then
    errors := errors.push "release_gate -> release:v1 absent"
  for e in specs do
    if !(e.id == "release_gate" && e.toPat == "release:v1") then
      let owners := cs.filter fun c =>
        if e.toPat == "release:v1" then
          match c.judge with | .edgeIds ids => ids.contains e.id | _ => false
        else match c.judge with
          | .checks names => names.any (patternMatches · e.check)
          | _ => false
      if owners.size != 1 then
        errors := errors.push s!"edge {e.id} ({e.check} -> {e.toPat}): {owners.size} condition owners"
  for c in cs do
    match c.judge with
    | .checks names =>
      for n in names do
        if !(specs.any (fun e => e.toPat != "release:v1" && patternMatches n e.check)) then
          errors := errors.push s!"{c.id}: named check {n} absent below release:v1"
    | .edgeIds ids =>
      for id in ids do
        if !(specs.any (fun e => e.id == id && e.toPat == "release:v1" && e.id != "release_gate")) then
          errors := errors.push s!"{c.id}: named release edge {id} absent"
    | .edgeKeys ids _ =>
      for id in ids do
        if !(specs.any (·.id == id)) then errors := errors.push s!"{c.id}: named edge {id} absent"
    | _ => pure ()
  return errors

/-- The public words for a book-II row: not required for release 1, and when it falls due. -/
def deferNote : String := "not required for release 1"
def deferDue : String := "due before work on Book II starts"

/-- Concrete-edge ownership follows coverage: release ids, otherwise check patterns. -/
def edgeOwners (cs : Array Condition) (e : ConcreteEdge) : Array Condition :=
  cs.filter fun c =>
    if e.toNode == "release:v1" then
      match c.judge with | .edgeIds ids => ids.contains e.id | _ => false
    else match c.judge with
      | .checks names => names.any (patternMatches · e.check)
      | _ => false

private def defersEdge (cs : Array Condition) (e : ConcreteEdge) : Bool :=
  let owners := edgeOwners cs e
  e.id != "release_gate" && owners.size == 1 && owners[0]!.cls == .bookII

/-- Ownership must be unique (release_gate into release:v1 is the one edge without an owner, as for coverage); a
    deferred edge's id must equal its check and name no staying edge, since receipts and the gate match by id; and
    every deferred target must retain a strict in-edge. -/
def deferralGaps (cs : Array Condition) (edges : Array ConcreteEdge) : Array String := Id.run do
  let mut gaps : Array String := #[]
  for e in edges do
    if !(e.id == "release_gate" && e.toNode == "release:v1") then
      let owners := edgeOwners cs e
      if owners.size != 1 then
        gaps := gaps.push s!"edge {e.key}: {owners.size} condition owners"
    if defersEdge cs e then
      if e.id != e.check then
        let msg := s!"edge {e.key}: deferred id {e.id} differs from its check {e.check}"
        if !gaps.contains msg then gaps := gaps.push msg
      if edges.any (fun other => other.id == e.id && !defersEdge cs other) then
        let msg := s!"edge id {e.id}: a deferred edge and a staying edge share it"
        if !gaps.contains msg then gaps := gaps.push msg
      if !(edges.any (fun other => other.toNode == e.toNode && !defersEdge cs other)) then
        let msg := s!"node {e.toNode}: only deferred in-edges"
        if !gaps.contains msg then gaps := gaps.push msg
  return gaps

/-- Sorted, unique ids; any ownership or retained-in-edge gap restores strict evaluation. -/
def deferredEdgeIds (cs : Array Condition) (edges : Array ConcreteEdge) : Array String := Id.run do
  if !(deferralGaps cs edges).isEmpty then return #[]
  let mut ids : Array String := #[]
  for e in edges do
    if defersEdge cs e && !ids.contains e.id then ids := ids.push e.id
  return ids.qsort (· < ·)

/-- Static check names of book-II rows; installed edge ids equal their check names (a test pins this, and
    `deferralGaps` turns deferral off where a deferred edge's id differs from its check). -/
def deferredCheckNames (cs : Array Condition) : Array String := Id.run do
  let mut names : Array String := #[]
  for c in cs do
    if c.cls != .bookII then continue
    let checks := match c.judge with
      | .checks ns | .edgeIds ns => ns
      | _ => #[]
    for name in checks do
      if !names.contains name then names := names.push name
  return names.qsort (· < ·)

/-- Static check names of non-release (private) book-II rows. -/
def deferredPrivateCheckNames (cs : Array Condition) : Array String := Id.run do
  let mut names : Array String := #[]
  for c in cs do
    if c.cls != .bookII then continue
    if let .checks ns := c.judge then
      for name in ns do
        if !names.contains name then names := names.push name
  return names.qsort (· < ·)

/-- A private edge's status other than pass is let through only when the engine defers its id, the id is a check of a
    private book-II row of this table matching `check` (`toNode != "release:v1"`), and the status is a plain `fail`
    (the engine's report gives a fail holding a `timeout:` finding as `timeout`, an edge with no result as
    `not evaluated`, and a missing edge's plain failure as `missing`). -/
def deferralExempts (deferred : Array String) (id check toNode status : String) : Bool :=
  status == "fail" && toNode != "release:v1" && id == check && deferred.contains id &&
    (deferredPrivateCheckNames conditions).any (fun n => patternMatches n check)

/-- Restore evaluation without deferral for a missing edge, a timeout (including a `timeout:` finding), a missing
    result or no result. A stored pass on a missing edge can still give a green base report. -/
def deferralHolds (e : ConcreteEdge) (results : Std.HashMap String EdgeResult) : Bool :=
  e.status == .missing ||
    (match results[e.key]? with
      | some .pass => false
      | some (.fail fs) => (EdgeResult.fail fs).timeoutStep?.isSome
      | _ => true)

/-- Node colours ignore deferred edges that pass or plainly fail, both their result and the upstream they read.
    Their upstream nodes remain judged by C5 and by release_gate's own from-nodes. When a deferred edge times out, is
    missing or has no result (`deferralHolds`), the whole run is judged as without deferral: the report is the one
    without deferral, with the same colours, counts and first timeout. All edges and results remain intact. -/
def evaluateGraphDeferring (deferred topo : Array String) (edges : Array ConcreteEdge)
    (results : Std.HashMap String EdgeResult) : ChainReport := Id.run do
  if deferred.isEmpty then return evaluateGraph topo edges results
  let strict := edges.filter (fun e => !deferred.contains e.id)
  let held := edges.filter (fun e => deferred.contains e.id && deferralHolds e results)
  if !held.isEmpty then return evaluateGraph topo edges results
  let core := evaluateGraph topo strict results
  return { core with
    edges := edges
    edgeResults := results
    missingEdgeCount := (edges.filter (·.status == .missing)).size }

/-- Every non-pass deferred result and missing deferred edge stays visible. On an expanded graph, a held run is
    release-green exactly when every stored edge result passes; append the holding clause only otherwise. -/
def deferredLines (cs : Array Condition) (edges : Array ConcreteEdge)
    (results : Std.HashMap String EdgeResult)
    (controlOf : String → Option String := fun _ => none) : Array String := Id.run do
  let conditionIds := (cs.filter (·.cls == .bookII)).map (·.id)
  if let some gap := (deferralGaps cs edges)[0]? then
    return #[s!"deferred: none: deferral off ({gap}); the checks of {String.intercalate " " conditionIds.toList} hold the release as work checks"]
  let ids := deferredEdgeIds cs edges
  let mine := edges.filter (fun e => ids.contains e.id)
  let mut lines : Array String := #[]
  let mut holding := 0
  for e in mine do
    let holds := deferralHolds e results
    if holds || results[e.key]? != some .pass then
      if holds then holding := holding + 1
      let (status, key, msg) : String × String × String :=
        if e.status == .missing then ("missing", "missing", "missing edge check")
        else match results[e.key]? with
          | some .pass => ("pass", "", "")
          | some (.fail fs) =>
            if let some step := (EdgeResult.fail fs).timeoutStep? then
              let m := (fs.find? (fun f => f.key.startsWith "timeout:")).map (·.msg) |>.getD "timeout"
              ("timeout", "timeout:" ++ step, m)
            else
              let f := (fs[0]?).getD { key := "fail", msg := "failed" }
              ("fail", f.key, f.msg)
          | some (.timeout step msg) => ("timeout", "timeout:" ++ step, msg)
          | some .missing => ("missing", "missing", "missing edge check")
          | none => ("not evaluated", "missing_result", "edge not evaluated")
      lines := lines.push s!"DEFERRED {e.key} {status} (control {(controlOf e.check).getD "unknown"}, not demanded for release v1, {deferDue}): {key}: {msg}"
  let holdNote := if holding == 0 || edges.all (fun e => results[e.key]? == some .pass) then ""
    else s!"; {holding} of them timed out, missing or not evaluated: those hold the release"
  return lines.push s!"deferred: {lines.size} of {mine.size} checks of {String.intercalate " " conditionIds.toList} not green; {deferNote} ({deferDue}); each still runs and is printed{holdNote}"

/-- T15's dry-run readiness: work is green and every emitted gate finding is classified; book-II is not required. -/
def ready (vs : Array Verdict) (unknown : Array Finding) : Bool :=
  unknown.isEmpty && !(vs.any (fun v => v.cls == .work && !v.green))

/-- R664.8: owner acts must also be green before the two private preparation files may be written. -/
def writable (vs : Array Verdict) (unknown : Array Finding) : Bool :=
  ready vs unknown && !(vs.any (fun v => v.cls == .act && !v.green))

def Judge.text : Judge → String
  | .badInput c => s!"badInput {c.text}"
  | .timeout => "timeout"
  | .allNodes => "allNodes"
  | .missingEdge => "missingEdge"
  | .selector => "selector"
  | .gateKeys ps => "gateKeys " ++ String.intercalate ", " ps.toList
  | .checks ns => "checks " ++ String.intercalate ", " ns.toList
  | .edgeIds ids => "edgeIds " ++ String.intercalate ", " ids.toList
  | .edgeKeys ids ps => "edgeKeys " ++ String.intercalate ", " ids.toList ++ ": " ++ String.intercalate ", " ps.toList

/-- Stable TSV, including the judge, so the executable itself documents the list (R771.7). -/
def conditionsLines (cs : Array Condition := conditions) : Array String :=
  #["id\tkind\tclass\tneeds\talias\ttext\tjudge"] ++ cs.map (fun c => String.intercalate "\t"
    [c.id, c.kind, c.cls.text, String.intercalate " " c.needs.toList, c.alias?.getD "", c.text, c.judge.text])

/-- The dry run's per-condition line; reasons retain finding, edge and node evidence. -/
def conditionLine (v : Verdict) : String :=
  if v.green then s!"CONDITION {v.id} GREEN"
  else
    let pre :=  if v.cls == .bookII then s!"{deferNote}, {deferDue}; " else ""
    s!"CONDITION {v.id} RED {v.cls.text} {pre}{v.reason}"

def unclassifiedLine (f : Finding) : String := s!"UNCLASSIFIED {f.key}: {f.msg}"

/-- One summary in table order's vocabulary; aliases stay visible in the row counts. -/
def prepareSummary (vs : Array Verdict) (unknown : Array Finding) : String :=
  let g := (vs.filter (·.green)).size
  let count := fun cls => (vs.filter (fun v => !v.green && v.cls == cls)).size
  -- Reciprocal aliases count once; an external aggregate alias adds no condition.
  let aliases := conditions.filter (fun c => c.alias?.any (fun a =>
    !(conditions.any (·.id == a)) || a < c.id))
  let distinct := conditions.size - aliases.size
  s!"release prepare: {vs.size} conditions ({distinct} distinct): {g} GREEN, {vs.size - g} RED ({count .work} work, {count .act} act, {count .after} after, {count .bookII} book-II); {unknown.size} unclassified; ready {if ready vs unknown then "yes" else "no"}"

end V1.Release
