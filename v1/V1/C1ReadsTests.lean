import V1.Reads

namespace V1.C1ReadsTests

private def contains (s part : String) : Bool := (s.splitOn part).length > 1

def run (bin tree reads heath gate work out : System.FilePath) : IO Nat := do
  let mut fails := 0
  let check := fun (name : String) (ok : Bool) (detail : String) => do
    IO.println s!"  {if ok then "PASS" else "FAIL"} c1.{name} {detail}"
    return if ok then 0 else 1
  let flags := #["--heath", heath.toString, "--gate", gate.toString, "--work", work.toString]
  let emitted ← runProcTimed bin.toString (#["reads", tree.toString, out.toString, "--emit"] ++ flags) none #[] (some 120000)
  fails := fails + (← check "reads_emit" (emitted.exitCode == 0 && !emitted.timedOut && contains emitted.stdout "tree=" && contains emitted.stdout "emitted read sets: units=3") (trimStr (emitted.stdout ++ emitted.stderr)))
  let unitsPath := out / "UNITS.tsv"
  let mut same := true
  let mut bound := true
  for u in #["I.1", "I.2", "I.3"] do
    let path := out / s!"read-sets/{u}.txt"
    if !(← isRegularFile path) then same := false; bound := false; continue
    let txt ← IO.FS.readFile path
    let expected ← IO.FS.readFile (reads / s!"read-sets/{u}.txt")
    same := same && txt == expected && !contains txt "<external>"
    let tsv ← IO.FS.readFile unitsPath
    bound := bound && contains tsv s!"{u}\t{Base.Sha256.digest txt.toUTF8}\tpending\tpending"
  fails := fails + (← check "reads_emit_exact_manifests" (same && bound) s!"same={same} digest_bound={bound}")
  let repeated ← runProcTimed bin.toString (#["reads", tree.toString, out.toString, "--emit"] ++ flags) none #[] (some 120000)
  fails := fails + (← check "reads_emit_overwrite" (repeated.exitCode == 2 && contains repeated.stdout "refusing to overwrite") (trimStr repeated.stdout))
  let noGate := System.FilePath.mk (out.toString ++ "-no-gate")
  let ng ← runProcTimed bin.toString #["reads", tree.toString, noGate.toString, "--emit", "--heath", heath.toString, "--work", work.toString] none #[] (some 120000)
  fails := fails + (← check "reads_emit_gate_required" (ng.exitCode == 2 && contains ng.stdout "gate rubric" && !(← isPathDir (noGate / "read-sets"))) (trimStr ng.stdout))
  let noHeath := System.FilePath.mk (out.toString ++ "-no-heath")
  let nh ← runProcTimed bin.toString #["reads", tree.toString, noHeath.toString, "--emit", "--gate", gate.toString, "--work", work.toString] none #[] (some 120000)
  fails := fails + (← check "reads_emit_heath_required" (nh.exitCode == 2 && contains nh.stdout "unbound keys" && !(← isPathDir (noHeath / "read-sets"))) (trimStr nh.stdout))
  let clean ← runProcTimed bin.toString (#["reads", tree.toString, reads.toString, "--quiet"] ++ flags) none #[] (some 120000)
  let hash := ((← treeSha256 tree).toOption.getD "").toList.take 12 |> String.ofList
  fails := fails + (← check "reads_tree_hash" (clean.exitCode == 0 && contains clean.stdout ("tree=" ++ hash) && hash.length == 12) (trimStr clean.stdout))
  -- A supplied store must bind the expected source keys, including partial locks.
  let emptyLock := System.FilePath.mk (out.toString ++ "-empty.lock")
  let partialLock := System.FilePath.mk (out.toString ++ "-partial.lock")
  let completeLock := System.FilePath.mk (out.toString ++ "-complete.lock")
  IO.FS.writeFile emptyLock ""
  let mut sourceRows : Std.HashMap String String := {}
  for u in #["I.1", "I.2", "I.3"] do
    let txt ← IO.FS.readFile (reads / s!"read-sets/{u}.txt")
    for line in txt.splitOn "\n" do
      if let [digest, key] := line.splitOn "  " then
        if key.startsWith "heath:" || key.startsWith "scan:" then sourceRows := sourceRows.insert key digest
  let rows := sourceRows.toList.toArray.qsort (fun a b => a.1 < b.1)
  IO.FS.writeFile completeLock (String.join (rows.toList.map fun (k, v) => s!"{v}  {k}\n"))
  IO.FS.writeFile partialLock s!"{sourceRows.getD "heath:v1-p010" ""}  heath:v1-p010\n"
  for (name, lock, shouldPass) in #[("empty_lock", emptyLock, false), ("partial_lock", partialLock, false), ("complete_lock", completeLock, true)] do
    let dst := System.FilePath.mk (out.toString ++ "-" ++ name)
    let r ← runProcTimed bin.toString #["reads", tree.toString, dst.toString, "--emit", "--heath", lock.toString, "--gate", gate.toString, "--work", work.toString] none #[] (some 120000)
    let outputExists ← isPathDir (dst / "read-sets")
    let ok := if shouldPass then r.exitCode == 0 else r.exitCode == 2 && contains r.stdout "missing bound source key" && !outputExists
    fails := fails + (← check ("reads_emit_" ++ name) ok (trimStr r.stdout))
  let emptyGate := System.FilePath.mk (out.toString ++ "-empty-gate.md")
  IO.FS.writeFile emptyGate "# Rubric\n<!-- PROMPT BODY -->\n  \n"
  let emptyGateOut := System.FilePath.mk (out.toString ++ "-empty-gate")
  let eg ← runProcTimed bin.toString #["reads", tree.toString, emptyGateOut.toString, "--emit", "--heath", heath.toString, "--gate", emptyGate.toString, "--work", work.toString] none #[] (some 120000)
  fails := fails + (← check "reads_emit_empty_gate" (eg.exitCode == 2 && contains eg.stdout "empty prompt body" && !(← isPathDir (emptyGateOut / "read-sets"))) (trimStr eg.stdout))
  for (name, file, body, detail) in #[
      ("empty_facts", "Certificate/Facts.lean", "import Lean\n#eval IO.FS.writeFile \"facts.json\" \"{\\\"propositions\\\":[]}\\n\"\n", "empty propositions array"),
      ("empty_graph", "Elements.lean", "-- no imported declarations\n", "no Elements declarations")
    ] do
    let td := System.FilePath.mk (out.toString ++ "-" ++ name ++ "-tree")
    syncTreeToWork tree td
    IO.FS.writeFile (td / file) body
    let dst := System.FilePath.mk (out.toString ++ "-" ++ name)
    let wk := System.FilePath.mk (out.toString ++ "-" ++ name ++ "-work")
    let r ← runProcTimed bin.toString #["reads", td.toString, dst.toString, "--emit", "--heath", heath.toString, "--gate", gate.toString, "--work", wk.toString] none #[] (some 120000)
    fails := fails + (← check ("reads_emit_" ++ name) (r.exitCode == 2 && contains r.stdout detail && !(← isPathDir (dst / "read-sets"))) (trimStr (r.stdout ++ r.stderr)))
  return fails

end V1.C1ReadsTests
