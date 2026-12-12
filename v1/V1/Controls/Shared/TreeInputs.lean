import V1.Controls.Core

namespace V1.Controls.Shared
open V1 V1.Chain V1.Controls

/-- Reject directory aliases before any core opens a descendant. A final-component
    lstat alone does not protect e.g. heath/I/05.md when heath is a symlink.
    Root cache/checker folders are not candidate inputs; outside inputs have their own resolver. -/
def withTreeInputs (inp : CoreIn) (action : IO CoreOut) : IO CoreOut := do
  try
    let entries ← walkTreeEntries inp.tree
      [] [".git", ".lake", ".v1-work", ".test-work", ".control-work", ".v1-inputs", "v1"] true
    for (rel, kind) in entries do
      if kind != .file then
        let anchor := if rel.contains ':' || (anchorForm? rel).isNone then hashAnchor rel else rel
        return .ofFindings #[inputUnreadable anchor s!"{rel}: symlink or special candidate input"]
  catch _ => return .ofFindings #[inputUnreadable "tree" "cannot inspect candidate inputs"]
  action

end V1.Controls.Shared
