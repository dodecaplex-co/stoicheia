import V1

namespace TestsW10a
open V1 V1.Chain V1.Controls

private def load (base : System.FilePath) (rel : String) : IO CoreIn := do
  match ← CoreIn.load (base / "testdata/chain" / rel) { fixtureMode := true } with
  | .ok x => return x
  | .error _ => throw (IO.userError s!"cannot load {rel}")

private def keys (o : CoreOut) : Array String := sortStrs (o.findings.map (·.key))
private def unit (inp : CoreIn) : BookIUnit := inp.units[0]!
private def keySet (base : System.FilePath) (id fixture : String) : IO (Array String) := do
  let inp ← load base (id ++ "/" ++ fixture)
  let out ← match id with
    | "A-25" => A25.core inp (unit inp)
    | "B-28" => B28.core inp
    | "B-88" => B88.core inp
    | _ => B89.core inp
  return keys out

private def oi (inp : CoreIn) : OutsideInputs :=
  { evidence? := inp.evidence?, policy? := inp.policy?, at? := inp.at?, release := inp.release, fixtureMode := true }

private def authorityShift (inp : CoreIn) (check : CoreIn → IO CoreOut) (path key : String) : IO Bool := do
  let early := { inp with at? := some "2026-11-24T07:59:59Z" }
  let before ← check early
  let after ← check inp
  let bd ← inputNodeDigests inp.units (oi early)
  let hd ← inputNodeDigests inp.units (oi inp)
  let touched := diffDigestNodes bd hd #["evaluation", "policy", "evidence"]
  let shifted := touched.any (fun (nd, _) => nd == "evaluation") &&
    !touched.any (fun (nd, _) => nd == "policy" || nd == "evidence")
  return shifted && (keys before).contains key && after.verdict == .pass &&
    generatedEdgeSpecs.any (fun e => e.check == path && e.fromPats.contains "evaluation")

/-- Review fix 01: B-89 walks the judged tree by the tree's own rules. Under the role glob `**`, a checkout holding
    `.git`, `.lake`, `.test-work` and `.DS_Store` beside the reviewed `Elements.lean` is green; a real source file no
    review covers is still red, and alone. -/
private def securityTreeWalk (base : System.FilePath) : IO Bool := do
  let inp ← load base "B-89/clean"
  let work := base / ".test-work" / "w10a-review-01"
  removePathRec work
  let tree := work / "tree"
  let policy := work / "policy"
  for d in [tree / ".git" / "hooks", tree / ".lake" / "build", tree / "v1" / ".test-work", policy] do
    IO.FS.createDirAll d
  IO.FS.writeBinFile (tree / "Elements.lean") (← IO.FS.readBinFile (inp.tree / "Elements.lean"))
  IO.FS.writeFile (tree / ".DS_Store") "finder metadata"
  IO.FS.writeFile (tree / ".git" / "hooks" / "pre-push.sample") "#!/bin/sh\n"
  IO.FS.writeFile (tree / ".lake" / "build" / "Elements.olean") "build product"
  IO.FS.writeFile (tree / "v1" / ".test-work" / "scratch.txt") "test work"
  IO.FS.writeFile (policy / "SECURITY.toml")
    "authority = \"R290.2\"\nroot = \"tree\"\n[[role]]\nname = \"verify\"\npaths = [\"**\"]\nmin_files = 1\n"
  let run := { inp with tree := tree, policy? := some policy }
  let cachesOnly ← B89.core run
  IO.FS.createDirAll (tree / "extra")
  IO.FS.writeFile (tree / "extra" / "Tool.lean") "-- a role file no review covers\n"
  let withReal ← B89.core run
  removePathRec work
  return cachesOnly.verdict == .pass && keys withReal == #["unreviewed:extra/Tool.lean:current_bytes"]

/-- Review fix 02: B-88 reads the pulls list as GitHub returns it (`state=closed`, a JSON array). A pull request closed
    unmerged (`merged_at` and `merge_commit_sha` null) is no merge and leaves the clean packet green; a `merged_at`
    that is neither a time nor null stays `input_malformed`. -/
private def branchReviewUnmerged (base : System.FilePath) : IO Bool := do
  let inp ← load base "B-88/clean"
  let some ev := inp.evidence? | return false
  let work := base / ".test-work" / "w10a-review-02"
  removePathRec work
  let landing := work / "evidence" / "landing"
  IO.FS.createDirAll landing
  for f in ["BRANCHES.tsv", "REVIEWS.tsv"] do
    IO.FS.writeBinFile (landing / f) (← IO.FS.readBinFile (ev / "landing" / f))
  let merged := "{\"number\":1,\"head\":{\"ref\":\"land/a\",\"sha\":\"1111111111111111111111111111111111111111\"},\"merge_commit_sha\":\"1111111111111111111111111111111111111111\",\"merged_at\":\"2026-11-23T12:00:00Z\"},{\"number\":2,\"head\":{\"ref\":\"land/b\",\"sha\":\"2222222222222222222222222222222222222222\"},\"merge_commit_sha\":\"2222222222222222222222222222222222222222\",\"merged_at\":\"2026-11-23T13:00:00Z\"}"
  let third := fun (mergedAt : String) =>
    "{\"number\":3,\"head\":{\"ref\":\"land/c\",\"sha\":\"3333333333333333333333333333333333333333\"},\"merge_commit_sha\":null,\"merged_at\":" ++ mergedAt ++ "}"
  let envelope := fun (body : String) =>
    "{\"schema\":\"stoicheia.observation/1\",\"observed_at\":\"2026-11-24T12:00:00Z\",\"repo\":\"private\",\"request\":\"GET /repos/fixture/private/pulls?state=closed&base=main\",\"status\":200,\"body\":[" ++ body ++ "]}\n"
  let run := { inp with evidence? := some (work / "evidence") }
  IO.FS.writeFile (landing / "MERGED.private.json") (envelope (merged ++ "," ++ third "null"))
  let unmerged ← B88.core run
  IO.FS.writeFile (landing / "MERGED.private.json") (envelope (merged ++ "," ++ third "7"))
  let badTime ← B88.core run
  removePathRec work
  return unmerged.verdict == .pass && keys badTime == #["input_malformed:evidence/landing/MERGED.private.json"]

def runW10aTests (base : System.FilePath) : IO Nat := do
  let mut fails := 0
  let mut checks : Array (String × Bool) := #[]
  let a ← load base "A-25/clean"
  let b ← load base "B-28/clean"
  checks := checks.push ("w10a.authority_A25_evaluation_closure", ← authorityShift a (fun i => A25.core i (unit i)) "exceptions_bound" "unapproved:T.1")
  checks := checks.push ("w10a.authority_B28_evaluation_closure", ← authorityShift b B28.core "cut_run_lines" "unapproved")
  let anchor ← match ← A25.loadExceptions a with
    | .ok rows => pure rows[0]!.anchor
    | .error _ => throw (IO.userError "clean register")
  let live ← A25.liveException? a "proof_citations" "I.1" anchor "extra:Postulate2"
  checks := checks.push ("w10a.exception_lookup_clean", live.isSome)
  let retired ← load base "A-25/clean-retired"
  let retiredOut ← A25.core retired (unit retired)
  let retiredRow ← A25.liveException? retired "proof_citations" "I.1" anchor "extra:Postulate2"
  checks := checks.push ("w10a.retired_register_valid_but_never_honored", retiredOut.verdict == .pass && retiredRow.isNone)
  for fixture in #["plant-two-path", "plant-before-word", "plant-stale", "plant-retired", "plant-scope", "plant-duplicate", "plant-bound-drop", "plant-bad-excuse", "plant-authority-schema"] do
    let inp ← load base ("A-25/" ++ fixture)
    let got ← A25.liveException? inp "proof_citations" "I.1" anchor "extra:Postulate2"
    checks := checks.push ("w10a.exception_lookup_refuses_" ++ fixture, got.isNone)
  let wrongCause ← A25.liveException? a "proof_citations" "I.1" anchor "extra:Prop2"
  let wrongUnit ← A25.liveException? a "proof_citations" "I.2" anchor "extra:Postulate2"
  checks := checks.push ("w10a.lookup_exact_cause_and_unit", wrongCause.isNone && wrongUnit.isNone)
  let badExcuse ← load base "A-25/plant-bad-excuse"
  let impossibleCause ← A25.liveException? badExcuse "proof_citations" "I.1" anchor "extra:Banana"
  checks := checks.push ("w10a.lookup_refuses_non_emittable_excuse", impossibleCause.isNone)
  let beforeWord ← load base "A-25/plant-before-word"
  let afterWord := { beforeWord with at? := some "2026-11-24T09:00:00Z" }
  let afterWordRow ← A25.liveException? afterWord "proof_citations" "I.1" anchor "extra:Postulate2"
  checks := checks.push ("w10a.two_path_word_eligible_at_its_instant", afterWordRow.isSome)
  for (id, left, right) in #[("A-25", "plant-unapproved", "plant-reordered"),
      ("B-28", "plant-old-run", "plant-reordered"), ("B-88", "plant-stale", "plant-reordered"),
      ("B-89", "plant-open-blocking", "plant-reordered")] do
    checks := checks.push ("w10a.packet_key_invariance_" ++ id, (← keySet base id left) == (← keySet base id right))
  for fixture in #["clean", "clean-prose", "clean-external"] do
    let i ← load base ("B-89/" ++ fixture)
    checks := checks.push ("w10a.security_" ++ fixture, (← B89.core i).verdict == .pass)
  let globCases := #[("*.lean", "Elements.lean", true), ("*.lean", "Elements/Foo.lean", false),
    ("Elements/**/*.lean", "Elements/Foo.lean", true), ("Elements/**/*.lean", "Elements/A/B.lean", true),
    ("**/keys?.txt", "keysA.txt", true), ("**/keys?.txt", "private/keysA.txt", true),
    ("**/keys?.txt", "private/keysAB.txt", false), (".github/**", ".github/workflows/test.yml", true)]
  checks := checks.push ("w10a.security_glob_boundaries", globCases.all (fun (p, s, expected) => B89.glob p s == expected))
  checks := checks.push ("w10a.security_tree_walk_skips_caches", ← securityTreeWalk base)
  checks := checks.push ("w10a.branch_review_skips_unmerged", ← branchReviewUnmerged base)
  let specs ← match ← parseLinksToml (base / "chain/LINKS.toml") with
    | .ok s => pure s
    | .error _ => throw (IO.userError "generated map")
  let graph := expandGraph specs a.units
  checks := checks.push ("w10a.full_map_reaches_release", graph.isOk)
  let beforeJoins := specs.map fun sp =>
    if sp.id == "book_complete" then { sp with fromPats := sp.fromPats.filter (· != "clear:u") }
    else if sp.id == "release_gate" then { sp with fromPats := sp.fromPats.filter (· != "cut:I") }
    else sp
  checks := checks.push ("w10a.missing_joins_refused", !(expandGraph beforeJoins a.units).isOk)
  -- A hash with decimal digits remains a tagged content anchor; this is not a position.
  let decimal := hashAnchor "47" 8
  let hashCases := #[(A25.control, "clear:I.1", "scope:" ++ decimal),
    (B28.control, "cut:I", "run_private:I.1:" ++ decimal),
    (B88.control, "release:v1", "review_stale:" ++ decimal),
    (B89.control, "release:v1", "open_finding:" ++ decimal ++ ":FindingAlpha")]
  checks := checks.push ("w10a.all_decimal_hash_anchor", decimal == "h31489056" &&
    hashCases.all (fun (c, target, key) => (keyLintFor c target key).isNone))
  for (name, ok) in checks do
    IO.println s!"  {if ok then "PASS" else "FAIL"} {name}"
    if !ok then fails := fails + 1
  return fails
end TestsW10a
