import V1.Controls.P05
import V1.Common
import V1.Reads
import V1.Chain.Types
import V1.Release.Conditions
import V1.Chain.Inputs
import V1.Controls.Core
import V1.Controls.Adapt
import V1.Controls.B09
import V1.Controls.A59
import V1.Carry

/-!
# X10: the release node (with B-107 folded)

Owns the two release-boundary edges:
- `book_complete` (order 290, `index, certificate, graph, companions, axioms-doc, figures:u, lint, clear:u, bookzero-audit -> book:I`):
  moved from `V1/Chain/Checks.lean` with E1's rewrites (`ctx.` -> `inp.`, legacy result helper -> `CoreOut.ofLegacy`);
  since r88 (F1a) a required file that is present but unreadable or of zero bytes is an input finding, not complete;
  since r91 (F4) one reached through a symlinked or non-folder ancestor is `input_unreadable`, never opened.
- `release_gate` (order 300, `book:I, wholebook:I, evidence, release-inputs, process, policy, checker, evaluation, findings:I, process-ok, cut:I -> release:v1`):
  replaces the FIX5 pass-through with the real release decision (`specs/g0/X10.md`, R603.14, R610.9, L6), with
  `B-107` (`specs/g0/B-107.md`) folded into `X10.control.folds`:
  1. upstream chain state (every non-release node green, no missing edges);
  2. B-107 registry projection (`policy/REGISTRY.toml` -> `policy/REGISTRY.tsv` byte-for-byte via `emitRegistryTsv`),
     scope pin (the pinned registry's demanded set: R603.14's 81, 82 since R647.1), fold ownership (`Control.folds` + substantive route coverage), independent
     current-byte review from `evidence/process/p05/REVIEWED.tsv` only, and finalized actual-call coverage;
  3. read-copy transformation (`readCopySha`, R610.9), pre-read `policy/READ-COPY.toml` raw-byte policy pins in the
     gate rows of `evidence/reads/book/LAUNCH.tsv` and in `evidence/reads/units/CLEARANCE.toml`, both in A-59's forms
     (read by `A59.loadLaunches` and `A59.loadClearance`), and at-act `evidence/signoff/APPROVAL.toml`;
  4. non-authorizing private preparation receipt (`evidence/release/PRIVATE-RUN.toml`) bound to this cut's
     `MANIFEST.tsv` and running checker digests;
  5. immutable rehearsal decision payload (`evidence/release/DECISION.toml`) with cycle-free canonical
     `controls_sha256` and `chain_sha256` projections and complete sorted source inventory. The inventory leaves
     out the five act-time files written after the owner's word (R665.25, R774.6; `actTimePaths`): B-04, B-05 and
     B-24 judge them at `--at`, and a decision that lists one is refused (`decision_inputs`);
  6. granted, non-placeholder, non-pending owner word (`evidence/release/OWNER-WORD.toml`) verified against
     `policy/AUTHORITY.toml` (`CoreIn.authority` at `--at`, grant `release:v1`), tree digest, controls digest,
     decision payload bytes, and time order (`controls_proved_at <= given_at <= --at`). It is the release's one
     owner-word file (R664.11): B-04 (`tag_path`) reads it through `parseOwnerWordToml` and B-06 (`tag_name`) reads
     its `tag`, `given_at` and optional `ref` (the one key X10 allows and does not judge).

All shared-layer helpers not yet in `Core.lean` part 7 are written as twins (WAVE-RULES section 3).
-/

namespace V1.Controls.X10

open V1.Chain
open V1.Controls

/-! ## Core -/

/-! ### 1. Twins of `Core.lean` part 7 (W05) and packet I/O helpers -/

-- TWIN of Core.lean part 7 sha256Hex (W05): deleted at integration
private def sha256Hex (bytes : ByteArray) : String :=
  Base.Sha256.digest bytes

/-- Reject path traversal, and a symlink at any component below `root`. The walk starts from the root's real path: the
    root itself may be reached through an alias (`/tmp`, a linked packet folder), which the frozen resolver accepts and
    validates by real path (`Inputs.lean`, `resolveDirInput`; INTERFACE part 8), as `Core.readOutside` reads it. -/
private def checkNoSymlinkPath (root : System.FilePath) (rel anchor : String) :
    IO (Except Finding System.FilePath) := do
  if rel.isEmpty || rel.startsWith "/" || rel.contains '\\' || rel.contains '\x00' then
    return .error (inputMalformed anchor s!"invalid relative path '{rel}'")
  let segs := rel.splitOn "/"
  if segs.any (fun s => s.isEmpty || s == "." || s == "..") then
    return .error (inputMalformed anchor s!"non-canonical relative path '{rel}'")
  let realRoot ← try IO.FS.realPath root catch e =>
    if (match e with | .noFileOrDirectory .. => true | _ => false) then return .error (inputMissing anchor s!"missing {anchor}")
    else return .error (inputUnreadable anchor s!"cannot resolve the root of {anchor}: {e}")
  let rootMeta? ← try some <$> realRoot.symlinkMetadata catch _ => pure none
  match rootMeta? with
  | none => return .error (inputMissing anchor s!"missing {anchor}")
  | some m =>
    if m.type != .dir then
      return .error (inputUnreadable anchor s!"not a directory on path to {anchor}")
  let mut cur := realRoot
  let lastIdx := segs.length - 1
  for (seg, idx) in segs.zipIdx do
    cur := cur / seg
    let m? ← try some <$> cur.symlinkMetadata catch _ => pure none
    match m? with
    | none => return .error (inputMissing anchor s!"missing {anchor}")
    | some m =>
      if m.type == .symlink then
        return .error (inputUnreadable anchor s!"symlink refused at {anchor}")
      if idx < lastIdx && m.type != .dir then
        return .error (inputUnreadable anchor s!"non-directory component on path to {anchor}")
      if idx == lastIdx && m.type != .file then
        return .error (inputUnreadable anchor s!"non-regular file at {anchor}")
  return .ok cur

private def readPacketFileRaw (dir? : Option System.FilePath) (flagAnchor prefixAnchor rel : String) :
    IO (Except Finding (ByteArray × String)) := do
  let some root := dir?
    | return .error (inputMissing flagAnchor s!"missing {flagAnchor} directory")
  let anchor := s!"{prefixAnchor}/{rel}"
  let p ← match ← checkNoSymlinkPath root rel anchor with
    | .ok p => pure p
    | .error f => return .error f
  let bytes ← try
      IO.FS.readBinFile p
    catch e =>
      return .error (inputUnreadable anchor s!"cannot read {anchor}: {e}")
  if bytes.isEmpty then
    return .error (inputEmpty anchor s!"empty file {anchor}")
  match String.fromUTF8? bytes with
  | some txt => return .ok (bytes, txt)
  | none => return .error (inputUnreadable anchor s!"invalid UTF-8 in {anchor}")

-- TWIN of Core.lean part 7 readEvidence (W05): deleted at integration
private def readEvidence (inp : CoreIn) (rel : String) : IO (Except Finding String) := do
  match ← readPacketFileRaw inp.evidence? "--evidence" "evidence" rel with
  | .ok (_, txt) => return .ok txt
  | .error f => return .error f

-- TWIN of Core.lean part 7 readPolicy (W05): deleted at integration
private def readPolicy (inp : CoreIn) (rel : String) : IO (Except Finding String) := do
  match ← readPacketFileRaw inp.policy? "--policy" "policy" rel with
  | .ok (_, txt) => return .ok txt
  | .error f => return .error f

private partial def listRegularNoSymlinks (root : System.FilePath) (rel anchorPrefix : String)
    (acc : Array String) : IO (Except Finding (Array String)) := do
  let dir := if rel.isEmpty then root else root / rel
  let entries ← try dir.readDir catch e =>
    return .error (inputUnreadable s!"{anchorPrefix}/{rel}" s!"cannot read directory: {e}")
  let mut out := acc
  for entry in entries do
    let name := entry.fileName
    let childRel := if rel.isEmpty then name else rel ++ "/" ++ name
    let anchor := s!"{anchorPrefix}/{childRel}"
    let m ← try entry.path.symlinkMetadata catch e =>
      return .error (inputUnreadable anchor s!"cannot stat {anchor}: {e}")
    match m.type with
    | .dir =>
      match ← listRegularNoSymlinks root childRel anchorPrefix out with
      | .ok next => out := next
      | .error f => return .error f
    | .file => out := out.push anchor
    | _ => return .error (inputUnreadable anchor s!"symlink or special file refused: {anchor}")
  return .ok out

-- TWIN of Core.lean part 7 listEvidence (W05): deleted at integration
private def listEvidence (inp : CoreIn) (sub : String) : IO (Except Finding (Array String)) := do
  let some ed := inp.evidence?
    | return .error (inputMissing "--evidence" "missing --evidence directory")
  let anchor := if sub.isEmpty then "evidence" else s!"evidence/{sub}"
  let target := if sub.isEmpty then ed else ed / sub
  let m? ← try some <$> target.symlinkMetadata catch _ => pure none
  match m? with
  | none => return .error (inputMissing anchor s!"missing {anchor}")
  | some m =>
    if m.type == .symlink then return .error (inputUnreadable anchor s!"symlink refused: {anchor}")
    if m.type != .dir then return .error (inputUnreadable anchor s!"not a directory: {anchor}")
  match ← listRegularNoSymlinks target "" anchor #[] with
  | .ok xs => return .ok (sortStrs xs)
  | .error f => return .error f

-- TWIN of Core.lean part 7 parseTsvStrict (W05): deleted at integration
private def parseTsvStrict (anchor : String) (txt : String) (header : Array String) :
    Except Finding (Array (Array String)) := do
  let norm := txt.replace "\r\n" "\n"
  if norm.isEmpty then throw (inputEmpty anchor s!"{anchor}: empty TSV")
  let rawLines := norm.splitOn "\n"
  let lines := if rawLines.getLast? == some "" then rawLines.dropLast else rawLines
  if lines.isEmpty then throw (inputEmpty anchor s!"{anchor}: empty TSV")
  let gotHeader := (lines.head!.splitOn "\t").toArray
  if gotHeader != header then
    throw (inputMalformed anchor s!"{anchor}: header mismatch (expected {String.intercalate "\\t" header.toList})")
  let dataLines := lines.drop 1
  if dataLines.isEmpty then
    throw (inputEmpty anchor s!"{anchor}: zero data rows")
  let mut rows : Array (Array String) := #[]
  for (ln, idx) in dataLines.zipIdx do
    if ln.isEmpty then
      throw (inputMalformed anchor s!"{anchor}: blank line at data row {idx + 1}")
    let fields := (ln.splitOn "\t").toArray
    if fields.size != header.size then
      throw (inputMalformed anchor s!"{anchor}: data row {idx + 1} has {fields.size} columns, expected {header.size}")
    if fields.back!.isEmpty then
      throw (inputMalformed anchor s!"{anchor}: data row {idx + 1} has empty trailing field")
    rows := rows.push fields
  return rows

-- TWIN of Core.lean part 7 parseTomlStrict (W05): deleted at integration
private def parseTomlStrict (anchor : String) (txt : String) : Except Finding Base.Value :=
  match parseTomlStr txt with
  | .ok v => .ok v
  | .error e => .error (inputMalformed anchor s!"{anchor}: {e}")

/-! ### 2. Small key, TOML, and string utilities -/

/-- A control or registry id as a key anchor: `self` for X10 itself (a key never names its own control), the id when it
    is an anchor (`A-98`, `E13`, `B-107`), else its `hashAnchor` (r88 F8). `REGISTRY.toml` and the controls report hold
    an id as any non-empty single-line string, so one like `row0` (a word ending in a digit), `bad id` (whitespace) or
    `a:b` (two segments) has no anchor form; the id itself goes in `msg`. The fallback of B-22's and B-91's `keyAnchor`:
    an anchor that is empty, holds `:`, or that `anchorForm?` refuses is hashed, an ordinary one is itself. -/
private def anchorForControl (ctrlId : String) : String :=
  if ctrlId == "X10" then "self"
  else if !ctrlId.contains ':' && (anchorForm? ctrlId).isSome then ctrlId
  else hashAnchor ctrlId

private def safeNodeAnchor (nd : String) : String :=
  let segs := nd.splitOn ":"
  if !segs.isEmpty && segs.all (fun s => s != "X10" && (anchorForm? s).isSome) then nd
  else hashAnchor nd

private def safeEdgeAnchor (edgeId : String) : String :=
  if edgeId != "X10" && (anchorForm? edgeId).isSome then edgeId
  else hashAnchor edgeId

/-- A packet path as a key anchor (FROZEN-FIRST part 5): the path when it is one, else its `hashAnchor`. A file name
    with whitespace has no anchor form, and one with `:` would split into two anchors; the path itself goes in `msg`. -/
private def safePathAnchor (p : String) : String :=
  if !p.contains ':' && anchorForm? p == some "path" then p
  else hashAnchor p

/-- A tree-relative path of the candidate as a key anchor (r88 F1a, `book_complete`'s required files): the path when it
    is an anchor (`book/I/01.md`, and a root file such as `AXIOMS.md`, a `Name`), else its `hashAnchor`; the path
    itself goes in `msg`. -/
private def safeTreeAnchor (rel : String) : String :=
  if !rel.contains ':' && (anchorForm? rel).isSome then rel
  else hashAnchor rel

private def valBool? : Base.Value → Option Bool
  | .bool b => some b
  | _ => none

private def valFieldBool? (v : Base.Value) (k : String) : Option Bool :=
  valField? v k >>= valBool?

private def valStrList? (v? : Option Base.Value) : Option (Array String) :=
  match v? with
  | none => some #[]
  | some v => do
    let xs ← valList? v
    xs.mapM valStr?

private def checkAllowedKeys (anchor : String) (v : Base.Value) (allowed : Array String) : Except Finding Unit := do
  let some fields := valDict? v | throw (inputMalformed anchor s!"{anchor}: expected TOML table")
  for (k, _) in fields do
    if !allowed.contains k then
      throw (inputMalformed anchor s!"{anchor}: unexpected key '{k}'")

private def reqNonEmptySingleLine (anchor : String) (v : Base.Value) (k : String) : Except Finding String := do
  let some s := valFieldStr? v k
    | throw (inputMalformed anchor s!"{anchor}: missing string field '{k}'")
  if s.isEmpty || s.contains '\n' || s.contains '\r' then
    throw (inputMalformed anchor s!"{anchor}: field '{k}' must be non-empty without line breaks")
  return s

private def reqNonEmptyStr (anchor : String) (v : Base.Value) (k : String) : Except Finding String := do
  let some s := valFieldStr? v k
    | throw (inputMalformed anchor s!"{anchor}: missing string field '{k}'")
  if (trimStr s).isEmpty then
    throw (inputMalformed anchor s!"{anchor}: empty field '{k}'")
  return s

private def reqHex64 (anchor : String) (v : Base.Value) (k : String) : Except Finding String := do
  let s ← reqNonEmptySingleLine anchor v k
  if !isHexLower64 s then
    throw (inputMalformed anchor s!"{anchor}: field '{k}' must be 64 lower-case hex digits")
  return s

private def reqRfc3339 (anchor : String) (v : Base.Value) (k : String) : Except Finding (String × Instant) := do
  let s ← reqNonEmptySingleLine anchor v k
  let some inst := parseRfc3339 s
    | throw (inputMalformed anchor s!"{anchor}: field '{k}' ('{s}') is not RFC 3339 with seconds and offset")
  return (s, inst)

private def tomlEscape (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    if c == '"' then out := out ++ "\\\""
    else if c == '\\' then out := out ++ "\\\\"
    else if c == '\n' then out := out ++ "\\n"
    else if c == '\t' then out := out ++ "\\t"
    else if c == '\r' then out := out ++ "\\r"
    else out := out.push c
  return out.push '"'

private def findAllSub (haystack needle : String) : Array Nat := Id.run do
  let h := haystack.toList.toArray
  let n := needle.toList.toArray
  if n.isEmpty || n.size > h.size then return #[]
  let mut out : Array Nat := #[]
  let mut pos := 0
  while pos + n.size <= h.size do
    match findSubFrom h n pos with
    | some idx =>
      out := out.push idx
      pos := idx + 1
    | none => break
  return out

private def splitRawLinesPreserveEol (s : String) : Array (String × String) := Id.run do
  let cs := s.toList.toArray
  let mut out : Array (String × String) := #[]
  let mut lineStart := 0
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '\n' then
      let bodyEnd := if i > lineStart && cs[i - 1]! == '\r' then i - 1 else i
      let body := String.ofList (cs.extract lineStart bodyEnd).toList
      let eol := String.ofList (cs.extract bodyEnd (i + 1)).toList
      out := out.push (body, eol)
      lineStart := i + 1
    i := i + 1
  if lineStart < cs.size then
    out := out.push (String.ofList (cs.extract lineStart cs.size).toList, "")
  return out

private def dedupSorted (xs : Array String) : Array String := Id.run do
  let sorted := sortStrs xs
  let mut out : Array String := #[]
  for x in sorted do
    if out.back? != some x then
      out := out.push x
  return out

/-! ### 3. `book_complete` core (moved from `V1/Chain/Checks.lean` with E1's five rewrites; r88 F1a adds the empty and
    unreadable file findings; r91 F4 refuses a link on a required file's path) -/

/-- r88 F1a: one required file of `book_complete`. Not a regular file (absent, a folder, a symlink): `missing:<rel>`,
    the FIX5 key the edge's route plants (`plant-book-complete` deletes `AXIOMS.md`), unchanged. A path that
    cannot be examined, or a regular file that cannot be read, is `input_unreadable:<rel>`; a zero-byte regular file is
    `input_empty:<rel>`. Only the first byte is read.
    r91 F4: each component of `rel` below the tree is examined in turn without following links (`checkedTreePath`'s
    rule), so no file is opened through a link: an absent folder on the way is `missing:<rel>` (the file is absent);
    a folder on the way that is a symlink or not a folder (a link to a folder outside the tree, a regular file) is
    `input_unreadable:<rel>`, as `checkNoSymlinkPath` refuses one. The tree itself may be an alias. -/
private def requiredFileFinding? (tree : System.FilePath) (rel : String) : IO (Option Finding) := do
  let parts := (rel.splitOn "/").toArray
  let mut p := tree
  for i in [:parts.size] do
    p := p / parts[i]!
    let m? : Except IO.Error IO.FS.Metadata ← try
        let m ← p.symlinkMetadata
        pure (.ok m)
      catch e => pure (.error e)
    match m? with
    | .error (.noFileOrDirectory ..) =>
      return some { key := s!"missing:{rel}", msg := s!"missing {rel}" }
    | .error e =>
      return some (inputUnreadable (safeTreeAnchor rel) s!"cannot examine {rel}: {e}")
    | .ok m =>
      if i + 1 < parts.size then
        if m.type != .dir then
          let onPath := String.intercalate "/" (parts.toList.take (i + 1))
          return some (inputUnreadable (safeTreeAnchor rel)
            s!"cannot examine {rel}: {onPath} on its path is a symlink or not a folder (no link is followed)")
      else if m.type != .file then
        return some { key := s!"missing:{rel}", msg := s!"missing {rel}" }
  let firstByte : Except String ByteArray ← try
      let b ← IO.FS.withFile p .read (fun h => h.read 1)
      pure (.ok b)
    catch e => pure (.error (toString e))
  match firstByte with
  | .error e => return some (inputUnreadable (safeTreeAnchor rel) s!"cannot read {rel}: {e}")
  | .ok b =>
    if b.isEmpty then return some (inputEmpty (safeTreeAnchor rel) s!"empty file {rel} (zero bytes)")
    return none

-- 16. book_complete: index, certificate, graph, companions, axioms-doc, figures:u, proof:u -> book:I
-- (The line above does not give this edge's `from`: that is `control.edges` in section 10, which adds `lint`,
-- `clear:u` and `bookzero-audit` and holds no `proof:u`.)
def bookCompleteCore (inp : CoreIn) : IO CoreOut := do
  let mut fs : Array Finding := #[]
  if inp.units.isEmpty then
    fs := fs.push { key := "no_units", msg := "no Book I proposition units in units/units.json" }
  for rel in #["book/I/index.md", "book/I/front.md", "CERTIFICATE.md", "GRAPH.md", "AXIOMS.md"] do
    if let some f ← requiredFileFinding? inp.tree rel then
      fs := fs.push f
  for u in inp.units do
    let nn := pad2 u.num
    for rel in #[s!"Elements/BookI/Prop{nn}.lean", s!"heath/I/{nn}.md", s!"book/I/{nn}.md",
                 s!"mishnah/I/{nn}.md", s!"reading/I/{nn}.md", s!"review/I/{nn}.toml"] do
      if let some f ← requiredFileFinding? inp.tree rel then
        fs := fs.push f
  return CoreOut.ofLegacy fs

/-! ### 4. Read-copy policy, `readCopySha`, X10's pin validator, and at-act approval (R610.9) -/

structure ReadCopyPolicy where
  path : String
  linePrefix : String
  lineSuffix : String
  placeholder : String
  rawBytesSha : String
  deriving Repr, BEq, Inhabited

def readCopyFixedPath : String := "RELEASE-NOTES.md"

def parseReadCopyPolicy (txt : String) (rawBytes : ByteArray) : Except Finding ReadCopyPolicy := do
  let anchor := "policy/READ-COPY.toml"
  let doc ← parseTomlStrict anchor txt
  checkAllowedKeys anchor doc #["path", "prefix", "suffix", "placeholder"]
  let path ← reqNonEmptySingleLine anchor doc "path"
  if path != readCopyFixedPath then
    throw (inputMalformed anchor s!"{anchor}: path must be '{readCopyFixedPath}', got '{path}'")
  let linePrefix ← reqNonEmptySingleLine anchor doc "prefix"
  let lineSuffix ← reqNonEmptySingleLine anchor doc "suffix"
  let placeholder ← reqNonEmptySingleLine anchor doc "placeholder"
  return { path, linePrefix, lineSuffix, placeholder, rawBytesSha := sha256Hex rawBytes }

/-- Load `policy/READ-COPY.toml` and pin its exact raw file bytes (a comment-only edit changes `rawBytesSha`). -/
def loadReadCopyPolicy (inp : CoreIn) : IO (Except Finding ReadCopyPolicy) := do
  match ← readPacketFileRaw inp.policy? "--policy" "policy" "READ-COPY.toml" with
  | .error f => return .error f
  | .ok (bytes, txt) => return parseReadCopyPolicy txt bytes

/-- Replace only the unique sign-off name span between `prefix` and `suffix` with `placeholder`,
    preserving every other byte in `RELEASE-NOTES.md`. Returns `(transformedContent, originalNameSpan)`.
    The sign-off line is a whole line that starts with `prefix` and ends with `suffix`, each once, around a name: the
    line B-09 (`lineMatch`), A-59 (`anonymousText`, whose read copy A-59, E18 and `SignoffWrite` hash) and the name
    writer take. A line that only mentions the delimiters is not the sign-off line, and a sign-off line with other
    text before or after it is none. -/
def readCopyTransform (content : String) (policy : ReadCopyPolicy) : Except Finding (String × String) := do
  let anchor := policy.path
  let rawLines := splitRawLinesPreserveEol content
  let mut matchIdx? : Option (Nat × Nat × Nat) := none
  for idx in [:rawLines.size] do
    let (body, _) := rawLines[idx]!
    if !(body.startsWith policy.linePrefix && body.endsWith policy.lineSuffix) then continue
    if (body.splitOn policy.linePrefix).length != 2 || (body.splitOn policy.lineSuffix).length != 2 ||
        body.length <= policy.linePrefix.length + policy.lineSuffix.length then
      throw { key := mkKey "read_copy_undefined" [anchor],
              msg := s!"{anchor}: the sign-off line must hold the prefix once, a name, then the suffix once" }
    if matchIdx?.isSome then
      throw { key := mkKey "read_copy_undefined" [anchor],
              msg := s!"{anchor}: multiple lines match sign-off delimiters" }
    matchIdx? := some (idx, 0, body.length - policy.linePrefix.length - policy.lineSuffix.length)
  let some (mIdx, p0, sRel) := matchIdx?
    | throw { key := mkKey "read_copy_undefined" [anchor],
              msg := s!"{anchor}: no line matches sign-off prefix and suffix" }
  let (body, eol) := rawLines[mIdx]!
  let bodyChars := body.toList.toArray
  let before := String.ofList (bodyChars.extract 0 p0).toList
  let nameStart := p0 + policy.linePrefix.length
  let nameEnd := nameStart + sRel
  let nameSpan := String.ofList (bodyChars.extract nameStart nameEnd).toList
  if (trimStr nameSpan).isEmpty then
    throw { key := mkKey "read_copy_undefined" [anchor],
            msg := s!"{anchor}: empty name span between sign-off delimiters" }
  let afterStart := nameEnd + policy.lineSuffix.length
  let after := String.ofList (bodyChars.extract afterStart bodyChars.size).toList
  let newLine := before ++ policy.linePrefix ++ policy.placeholder ++ policy.lineSuffix ++ after
  let mut out := ""
  for idx in [:rawLines.size] do
    if idx == mIdx then
      out := out ++ newLine ++ eol
    else
      let (b, e) := rawLines[idx]!
      out := out ++ b ++ e
  return (out, nameSpan)

/-- r88 F5, F6: the candidate tree's regular files, tree-relative, as `V1.treeSha256` lists them (`walkRegularFiles tree
    defaultSkipDirs checkerRootSkipDirs`: those folders passed over, `.DS_Store` left out, a symlink or special file
    passed over), unsorted (the caller sorts with `sortStrs`, as `walkRegularFiles` does). Each folder's listing is
    sorted before it is walked, and nothing is thrown past the result: a folder that cannot be listed, or an entry that
    cannot be examined, is `input_unreadable:<anchor>` with its path in `msg`, the first in sorted order. `anchor` is the
    key the release's conditions (`V1/Release/Conditions.lean`) give the digest being made: `tree` for the candidate
    digest (X4, "The candidate tree can be hashed"; X37 and X43 are then not judged), `RELEASE-NOTES.md` for the read
    copy (X7; X8 to X12 then not judged), the anchor `prepareAnonymousReadCopy` already gave a tree that is no folder.
    An entry named `.v1-inputs`, at any depth, is never read: fixture mode passes over it (as
    `defaultSkipDirs ++ [".v1-inputs"]` did; a fixture's outside inputs sit in `<fixture>/.v1-inputs/`), and production
    refuses the whole tree on it, unread, rather than skip it: a release candidate holds no fixture inputs (`v1 cut`'s
    `book-I-include.txt` selects none, and E16 refuses a `MANIFEST.tsv` row under one), a skipped folder would be bytes
    of the candidate that no digest binds, and the digest of every tree production accepts stays `V1.treeSha256`'s. -/
private partial def listCandidateFiles (tree : System.FilePath) (fixtureMode : Bool) (anchor rel : String)
    (acc : Array String) : IO (Except Finding (Array String)) := do
  let dir := if rel.isEmpty then tree else tree / rel
  let entries ← try dir.readDir catch e =>
    return .error (inputUnreadable anchor
      s!"cannot list {if rel.isEmpty then "the candidate tree" else rel ++ "/ of the candidate tree"}: {e}")
  let mut out := acc
  for entry in entries.qsort (fun a b => a.fileName < b.fileName) do
    let name := entry.fileName
    let childRel := if rel.isEmpty then name else rel ++ "/" ++ name
    if name == ".v1-inputs" then
      if fixtureMode then continue
      return .error (inputUnreadable anchor
        s!"the candidate tree holds {childRel}, a fixture's outside inputs: a production tree holding one is refused, unread")
    if defaultSkipDirs.contains name || (rel.isEmpty && checkerRootSkipDirs.contains name) then continue
    let m ← try entry.path.symlinkMetadata catch e =>
      return .error (inputUnreadable anchor s!"cannot examine {childRel} of the candidate tree: {e}")
    match m.type with
    | .dir =>
      match ← listCandidateFiles tree fixtureMode anchor childRel out with
      | .ok next => out := next
      | .error f => return .error f
    | .file => if name != ".DS_Store" then out := out.push childRel
    | _ => pure ()
  return .ok out

/-- r88 F6: the tree manifest of `files` (`<sha256>  <rel>` lines in the given order, `V1.treeSha256`'s form) and its
    SHA-256, each file read under a catch: one that cannot be read is `input_unreadable:<anchor>` (as for
    `listCandidateFiles`) with its path in `msg`. `override rel`, when some, is hashed in place of the file's bytes
    (the read copy's transformed `RELEASE-NOTES.md`). -/
private def hashCandidateFiles (tree : System.FilePath) (anchor : String) (files : Array String)
    (override : String → Option ByteArray := fun _ => none) : IO (Except Finding String) := do
  let mut manifest := ""
  for rel in files do
    let read : Except String ByteArray ← match override rel with
      | some b => pure (.ok b)
      | none =>
        try
          let b ← IO.FS.readBinFile (tree / rel)
          pure (.ok b)
        catch e => pure (.error (toString e))
    let bytes ← match read with
      | .ok b => pure b
      | .error e => return .error (inputUnreadable anchor s!"cannot read {rel} of the candidate tree: {e}")
    manifest := manifest ++ sha256Hex bytes ++ "  " ++ rel ++ "\n"
  return .ok (sha256Hex manifest.toUTF8)

/-- The candidate tree SHA-256 or the input finding that stops it (r88 F5, F6), always `input_unreadable:tree` (a tree
    that is no folder, as before; one holding `.v1-inputs` in production; a folder or file that cannot be read, named in
    `msg`). `candidateTreeSha256` below gives its message, the gate (step 3) the finding itself. -/
private def candidateTreeDigest (tree : System.FilePath) (fixtureMode : Bool) : IO (Except Finding String) := do
  if !(← isPathDir tree) then return .error (inputUnreadable "tree" s!"not a directory: {tree}")
  match ← listCandidateFiles tree fixtureMode "tree" "" #[] with
  | .error f => return .error f
  | .ok files => hashCandidateFiles tree "tree" (sortStrs files)

/-- Candidate tree SHA-256: in production (`fixtureMode = false`), identical to `V1.treeSha256` on every tree it
    accepts, and a tree holding `.v1-inputs` is refused unread (r88 F5: the fixture inputs are never read in production);
    in fixture mode (`fixtureMode = true`), skips `.v1-inputs/` (matching `V1/Chain/Inputs.lean:265`
    `resolveNodeFiles`), because fixture outside inputs sit in `<fixture>/.v1-inputs/`. No walk or read throws past the
    result (r88 F6): an unreadable folder or file is the error, the message of its `input_unreadable:tree` finding. -/
def candidateTreeSha256 (tree : System.FilePath) (fixtureMode : Bool := false) : IO (Except String String) := do
  match ← candidateTreeDigest tree fixtureMode with
  | .ok s => return .ok s
  | .error f => return .error f.msg

/-- Prepare the anonymous read-copy bytes and hash using ONLY `policy/READ-COPY.toml` (no `APPROVAL.toml` needed).
    Returns `(transformedReleaseNotes, originalNameSpan, readCopySha)`. The tree is walked and hashed as
    `candidateTreeSha256` walks and hashes it (r88 F5, F6), each failure `input_unreadable:RELEASE-NOTES.md` (the
    policy's path, as for a tree that is no folder) with the cause in `msg`: in production a tree holding `.v1-inputs`
    is refused unread, and an unreadable folder or file is a finding, never an exception. -/
def prepareAnonymousReadCopy (tree : System.FilePath) (policy : ReadCopyPolicy) (fixtureMode : Bool := false) :
    IO (Except Finding (String × String × String)) := do
  if !(← isPathDir tree) then
    return .error (inputUnreadable policy.path s!"not a directory: {tree}")
  let targetFile := tree / policy.path
  if !(← isRegularFile targetFile) then
    return .error (inputMissing policy.path s!"missing {policy.path} for readCopySha")
  let txt ← match ← readUtf8File targetFile with
    | .ok s => pure s
    | .error e => return .error (inputUnreadable policy.path s!"{policy.path}: {e}")
  let (transformed, nameSpan) ← match readCopyTransform txt policy with
    | .ok pair => pure pair
    | .error f => return .error f
  let files ← match ← listCandidateFiles tree fixtureMode policy.path "" #[] with
    | .ok fs => pure (sortStrs fs)
    | .error f => return .error f
  let transformedBytes := transformed.toUTF8
  match ← hashCandidateFiles tree policy.path files
      (fun rel => if rel == policy.path then some transformedBytes else none) with
  | .ok sha => return .ok (transformed, nameSpan, sha)
  | .error f => return .error f

/-- X10's read-copy SHA-256 wrapper (R610.9):
    `treeSha256` of `tree` (walked as `candidateTreeSha256` walks it) with only the unique sign-off name span in
    `RELEASE-NOTES.md` replaced by `placeholder`.
    Nothing in `V1/` calls it (the gate calls `prepareAnonymousReadCopy` directly); `fixes/relforms-launch-test.lean` does. -/
def readCopySha (tree : System.FilePath) (policy : ReadCopyPolicy) (fixtureMode : Bool := false) :
    IO (Except Finding String) := do
  match ← prepareAnonymousReadCopy tree policy fixtureMode with
  | .ok (_, _, sha) => return .ok sha
  | .error f => return .error f

/-- X10's pre-read policy pin validator; no other control calls it.
    Missing or malformed pins fail closed (never filled from `currentPolicySha`); any byte change
    in `policy/READ-COPY.toml` (including a comment-only edit) emits `read_copy_policy_changed`. -/
def validateReadCopyPolicyPin (anchor recordedSha currentPolicySha : String) : Option Finding :=
  if !isHexLower64 recordedSha then
    some (inputMalformed anchor s!"{anchor}: missing or invalid read_copy_policy_sha256 '{recordedSha}'")
  else if recordedSha != currentPolicySha then
    some {
      key := mkKey "read_copy_policy_changed" [anchor]
      msg := s!"{anchor}: recorded read_copy_policy_sha256 '{recordedSha}' differs from current policy/READ-COPY.toml '{currentPolicySha}'"
    }
  else none

/-- The whole-book gate launches and the unit clearance, each in the one form the reads contract 2.7 gives them (A-59's
    columns and fields, as A-59, A-69 and E18 read them; gofaster8 relforms, U3), read by A-59's own loaders. X10 binds
    what it bound before in its own three-column tables:
    - `evidence/reads/book/LAUNCH.tsv` (`A59.loadLaunches`): at least three gate launches (`gate = yes`) of distinct
      readers, each `tree_sha256` the read-copy sha (else `red:wholebook:I`) and each `read_copy_policy_sha256` the raw
      sha of `policy/READ-COPY.toml` (else `read_copy_policy_changed:evidence/reads/book/LAUNCH.tsv`). Which readers
      they are is A-69's (`policy/READERS.toml`, data), no longer a list of names in this code; trial rows are A-59's.
    - `evidence/reads/units/CLEARANCE.toml` (`A59.loadClearance`): `tree_sha256` the read-copy sha (else
      `stale:clearance`), `clear` and `units` both the number of units in the tree (else `incomplete:clearance`; A-59's
      keys for the same faults), and its pin as above (`read_copy_policy_changed:evidence/reads/units/CLEARANCE.toml`). The file is one
      summary, not a row per unit, so the per-unit `red:clear:<u>` of the old table cannot come from it: a unit whose
      `clear:<u>` node is red is still named `red:clear:<u>` by step 7 (the upstream chain state). -/
private def validateReadCopyPinsAndReads (inp : CoreIn) (policy : ReadCopyPolicy) (rcSha : String) :
    IO (Array Finding) := do
  let mut fs : Array Finding := #[]
  -- 1. Whole-book gate launches: `evidence/reads/book/LAUNCH.tsv` in A-59's form
  let launchAnchor := "evidence/reads/book/LAUNCH.tsv"
  match ← V1.Controls.A59.loadLaunches inp with
  | .error f => fs := fs.push f
  | .ok launches =>
    let gates := launches.filter (·.gate)
    let mut badPinReported := false
    let mut badReadShaReported := false
    for l in gates do
      if l.treeSha != rcSha && !badReadShaReported then
        badReadShaReported := true
        fs := fs.push {
          key := mkKey "red" ["wholebook:I"]
          msg := s!"whole-book gate read of '{l.reader}' (job {l.job}) bound to tree {l.treeSha}, expected read-copy sha {rcSha}"
        }
      if let some pf := validateReadCopyPolicyPin launchAnchor l.policySha policy.rawBytesSha then
        if !badPinReported then
          badPinReported := true
          fs := fs.push pf
    let readers := dedupSorted (gates.map (·.reader))
    if readers.size < 3 && !badReadShaReported then
      fs := fs.push {
        key := mkKey "red" ["wholebook:I"]
        msg := s!"{launchAnchor}: {readers.size} gate whole-book read(s) of distinct readers, at least three required"
      }
  -- 2. Unit clearance: `evidence/reads/units/CLEARANCE.toml` in A-59's form
  let clearAnchor := "evidence/reads/units/CLEARANCE.toml"
  match ← V1.Controls.A59.loadClearance inp with
  | .error f => fs := fs.push f
  | .ok c =>
    if c.treeSha != rcSha then
      fs := fs.push {
        key := mkKey "stale" ["clearance"]
        msg := s!"{clearAnchor}: unit clearance bound to tree {c.treeSha}, expected read-copy sha {rcSha}"
      }
    if c.units != inp.units.size || c.clear != c.units then
      fs := fs.push {
        key := mkKey "incomplete" ["clearance"]
        msg := s!"{clearAnchor}: {c.clear} of {c.units} units clear; the tree has {inp.units.size} units"
      }
    if let some pf := validateReadCopyPolicyPin clearAnchor c.policySha policy.rawBytesSha then
      fs := fs.push pf
  return fs

/-- At-act approval in B-09's form, the one form of `evidence/signoff/APPROVAL.toml` (I1 step 38;
    `gofaster6/sol/g7-namewrite/task/specs/B-09-WRITER.md`, "Blocking conflict"): `ruling`, `supersedes` (optional),
    `attested_by`, `given_at`, `name_sha256` and one `[[line]]` (`path`, `prefix`, `suffix`), as `B09.core` reads it
    and the name writer writes it. The name is never in clear: the line must equal `policy/READ-COPY.toml`'s, and the
    NFC SHA-256 (`B09.nfc`) of the span the read-copy rule finds must equal `name_sha256`; a message shows at most the
    digest's first 12 hex, never a name. B-09 judges the authority fields (`ruling`, `attested_by`, `given_at`). -/
private def validateAtActApproval (inp : CoreIn) (policy : ReadCopyPolicy) (actualName : String) :
    IO (Array Finding) := do
  let anchor := "evidence/signoff/APPROVAL.toml"
  let txt ← match ← readEvidence inp "signoff/APPROVAL.toml" with
    | .ok s => pure s
    | .error f => return #[f]
  let doc ← match parseTomlStrict anchor txt with
    | .ok d => pure d
    | .error f => return #[f]
  if let .error f := checkAllowedKeys anchor doc #["ruling", "supersedes", "attested_by", "given_at", "name_sha256", "line"] then
    return #[f]
  let parsed : Except Finding (String × String × String × String) := do
    let sha ← reqHex64 anchor doc "name_sha256"
    let lines := (valField? doc "line" >>= valList?).getD #[]
    if lines.size != 1 then
      throw { key := mkKey "read_copy_undefined" [anchor],
              msg := s!"{anchor}: exactly one [[line]] sign-off definition is required, found {lines.size}" }
    let ln := lines[0]!
    checkAllowedKeys anchor ln #["path", "prefix", "suffix"]
    let p ← reqNonEmptySingleLine anchor ln "path"
    let pre ← reqNonEmptySingleLine anchor ln "prefix"
    let suf ← reqNonEmptySingleLine anchor ln "suffix"
    return (p, pre, suf, sha)
  let (p, pre, suf, sha) ← match parsed with
    | .ok t => pure t
    | .error f => return #[f]
  let sha12 := String.ofList (sha.toList.take 12)
  let placeholderSha := sha256Hex (V1.Controls.B09.nfc policy.placeholder).toUTF8
  let actualSha := sha256Hex (V1.Controls.B09.nfc actualName).toUTF8
  let mut fs : Array Finding := #[]
  if p != policy.path || pre != policy.linePrefix || suf != policy.lineSuffix then
    fs := fs.push {
      key := mkKey "read_copy_undefined" [anchor]
      msg := s!"{anchor}: at-act sign-off line definition (path/prefix/suffix) differs from policy/READ-COPY.toml"
    }
  if sha == placeholderSha || actualName == policy.placeholder then
    fs := fs.push {
      key := mkKey "read_copy_undefined" [policy.path]
      msg := s!"{policy.path}: sign-off line still holds placeholder text at release"
    }
  else if actualSha != sha then
    fs := fs.push {
      key := mkKey "read_copy_undefined" [policy.path]
      msg := s!"{policy.path}: the signed name's NFC SHA-256 differs from {anchor} name_sha256 {sha12}"
    }
  return fs

/-! ### 5. B-107 (folded into X10): Registry projection, coverage, review gate, and call coverage -/

def registryTsvColumns : Array String := #[
  "id", "source", "group", "scope", "kind", "release", "needs_owner", "status",
  "what", "red_when", "covers", "merged_from", "v1_disposition", "fold_into",
  "fold_class", "mark", "mark_by", "owner_answer"
]

structure RegistryRow where
  id : String
  scope : String
  kind : String
  release : String
  v1Disposition : String
  foldInto : Array String
  foldClass : String
  mark : String
  /-- Projected 18 column values in `registryTsvColumns` order (lists joined by `" "`, absent empty). -/
  columns : Array String
  deriving Repr, BEq, Inhabited

private def projectRegistryField (anchor id col : String) (v? : Option Base.Value) :
    Except Finding String := do
  match v? with
  | none => return ""
  | some (.str s) =>
    let t := Base.text s
    if t.contains '\t' || t.contains '\n' || t.contains '\r' then
      throw (inputMalformed anchor s!"{anchor}: {id}.{col} contains forbidden tab or newline")
    return t
  | some (.list xs) =>
    let mut parts : Array String := #[]
    for x in xs do
      let some s := valStr? x
        | throw (inputMalformed anchor s!"{anchor}: {id}.{col} list holds non-string element")
      if s.contains '\t' || s.contains '\n' || s.contains '\r' then
        throw (inputMalformed anchor s!"{anchor}: {id}.{col} list item contains forbidden tab or newline")
      parts := parts.push s
    return String.intercalate " " parts.toList
  | some _ =>
    throw (inputMalformed anchor s!"{anchor}: {id}.{col} must be a string or list of strings")

private def parseFoldIntoField (anchor id : String) (v? : Option Base.Value) :
    Except Finding (Array String) := do
  match v? with
  | none => return #[]
  | some (.str s) =>
    let t := trimStr (Base.text s)
    return if t.isEmpty then #[] else (t.splitOn " ").filter (!·.isEmpty) |>.toArray
  | some (.list xs) =>
    let mut out : Array String := #[]
    for x in xs do
      let some s := valStr? x
        | throw (inputMalformed anchor s!"{anchor}: {id}.fold_into contains non-string")
      let t := trimStr s
      if !t.isEmpty then out := out.push t
    return out
  | some _ => throw (inputMalformed anchor s!"{anchor}: {id}.fold_into must be string or string list")

def parseRegistryToml (anchor : String) (txt : String) : Except Finding (Array RegistryRow) := do
  let doc ← parseTomlStrict anchor txt
  let some arr := valField? doc "control" >>= valList?
    | throw (inputMalformed anchor s!"{anchor}: missing [[control]] array")
  if arr.isEmpty then
    throw (inputEmpty anchor s!"{anchor}: [[control]] array is empty")
  let mut rows : Array RegistryRow := #[]
  let mut seen : Std.HashSet String := {}
  for (cv, idx) in arr.zipIdx do
    if (valDict? cv).isNone then
      throw (inputMalformed anchor s!"{anchor}: control[{idx}] is not a TOML table")
    let id ← reqNonEmptySingleLine anchor cv "id"
    if seen.contains id then
      throw (inputMalformed anchor s!"{anchor}: duplicate registry control id '{id}'")
    seen := seen.insert id
    let mut cols : Array String := #[]
    for col in registryTsvColumns do
      let v ← projectRegistryField anchor id col (valField? cv col)
      cols := cols.push v
    let scope := cols[3]!
    let kind := cols[4]!
    let release := cols[5]!
    let v1Disposition := cols[12]!
    let foldInto ← parseFoldIntoField anchor id (valField? cv "fold_into")
    let foldClass := cols[14]!
    let mark := cols[15]!
    rows := rows.push { id, scope, kind, release, v1Disposition, foldInto, foldClass, mark, columns := cols }
  return rows

/-- The canonical TSV projection of `REGISTRY.toml` (B-107; takes over `refs/registry-projection.sh`). -/
def emitRegistryTsv (rows : Array RegistryRow) : String := Id.run do
  let mut out := String.intercalate "\t" registryTsvColumns.toList ++ "\n"
  for r in rows do
    out := out ++ String.intercalate "\t" r.columns.toList ++ "\n"
  return out

/-- Emit `REGISTRY.tsv` directly from `REGISTRY.toml` text (for `v1 registry emit tsv` module request). -/
def emitRegistryTsvFromToml (tomlTxt : String) : Except String String :=
  match parseRegistryToml "policy/REGISTRY.toml" tomlTxt with
  | .ok rows => .ok (emitRegistryTsv rows)
  | .error f => .error f.msg

structure ControlRecordInfo where
  id : String
  release : String := "v1"
  status : String := "PRESENT"   -- "PRESENT" | "ABSENT" | "UNRUN"
  folds : Array String := #[]
  checks : Array String := #[]
  substantiveKeys : Array String := #[]
  source : String := ""
  author : String := ""
  sourceSha256 : String := ""
  hasSubstantiveRoute : Bool := true
  reason : String := ""
  deriving Repr, BEq, Inhabited

structure ControlsReport where
  v1Sha256 : String
  linksSha256 : String
  registrySha256 : String
  provedAt : String
  entries : Array ControlRecordInfo
  callCoverageComplete : Bool := false
  calledChecks : Array String := #[]
  deriving Repr, BEq, Inhabited

structure ReviewRow where
  path : String
  sha256 : String
  date : String
  review : String
  verdict : String
  reviewer : String
  deriving Repr, BEq, Inhabited

/-- `REVIEWED.tsv` in P05's one form, read by P05's own reader (`P05.parseReviewed`; gofaster8 relforms, U5): the five
    columns `path sha256 date review verdict`, or six with `reviewer` (empty on old rows), and a row repeating the header
    skipped (the review script's non-counting row). X10 had a stricter twin (exactly six columns, no empty field, no
    header-repeat row) that refused boot's five-column table, so no one file served both P05 and X10. A row without a
    recorded reviewer still parses; `reviewFindings` does not count it as an independent review. -/
def parseReviewedTsv (anchor : String) (txt : String) : Except Finding (Array ReviewRow) := do
  let rows ← V1.Controls.P05.parseReviewed anchor txt
  return rows.map fun r => ({
    path := trimStr r.path, sha256 := trimStr r.sha256, date := trimStr r.date, review := trimStr r.review,
    verdict := trimStr r.verdict, reviewer := trimStr r.reviewer } : ReviewRow)

/-- Pure B-107 registry coverage check: disposition discipline, the scope pin (a count only when a caller gives one: the set is held by the registry pin), unique fold ownership with
    substantive route coverage, and optional reader-fold rubric binding. -/
def registryCoverage (rows : Array RegistryRow) (ctrls : Array ControlRecordInfo)
    (rubricBoundIds : Array String := #[]) (checkReaderFolds : Bool := false)
    (expectedDemandedCount? : Option Nat := none)
    (deferredChecks : Array String := #[]) : Array Finding := Id.run do
  let mut fs : Array Finding := #[]
  let mut ctrlById : Std.HashMap String ControlRecordInfo := {}
  for c in ctrls do
    ctrlById := ctrlById.insert c.id c

  -- Fold hygiene across real controls (FROZEN-FIRST 6.2; B-107 plant 7: two owners refused)
  let mut foldOwners : Std.HashMap String (Array String) := {}
  for c in ctrls do
    let mut localSeen : Std.HashSet String := {}
    for fid in c.folds do
      if fid.isEmpty || fid == c.id then
        fs := fs.push {
          key := mkKey "fold_unbound" [anchorForControl c.id]
          msg := s!"control {c.id} has invalid self or empty fold '{fid}'"
        }
      else if localSeen.contains fid then
        fs := fs.push {
          key := mkKey "fold_unbound" [anchorForControl fid]
          msg := s!"control {c.id} lists folded row '{fid}' twice"
        }
      else
        localSeen := localSeen.insert fid
        foldOwners := foldOwners.insert fid ((foldOwners.getD fid #[]).push c.id)

  let mut rowById : Std.HashMap String RegistryRow := {}
  for r in rows do
    rowById := rowById.insert r.id r

  for (fid, owners) in foldOwners.toList do
    if owners.size > 1 then
      fs := fs.push {
        key := mkKey "fold_unbound" [anchorForControl fid]
        msg := s!"folded row {fid} is claimed by multiple controls: {String.intercalate ", " (sortStrs owners).toList}"
      }
    match rowById[fid]? with
    | none =>
      fs := fs.push {
        key := mkKey "fold_unbound" [anchorForControl fid]
        msg := s!"claimed fold '{fid}' does not exist in REGISTRY.toml"
      }
    | some rr =>
      if rr.v1Disposition != "folded" then
        fs := fs.push {
          key := mkKey "fold_unbound" [anchorForControl fid]
          msg := s!"claimed fold '{fid}' has v1_disposition '{rr.v1Disposition}' (expected 'folded')"
        }

  let mut demandedCount := 0
  for r in rows do
    let isV1 := r.release == "v1" || r.release == "all"
    let disp := r.v1Disposition
    if isV1 && disp.isEmpty then
      fs := fs.push {
        key := mkKey "disposition" [anchorForControl r.id]
        msg := s!"{r.id}: release '{r.release}' row has no v1_disposition"
      }
      continue
    if !disp.isEmpty && !(#["demanded", "folded", "marked"].contains disp) then
      fs := fs.push {
        key := mkKey "disposition" [anchorForControl r.id]
        msg := s!"{r.id}: unknown v1_disposition '{disp}'"
      }
      continue
    if disp == "marked" then
      if isV1 then
        fs := fs.push {
          key := mkKey "disposition" [anchorForControl r.id]
          msg := s!"{r.id}: marked row ({r.mark}) still has release '{r.release}'"
        }
      continue
    if disp == "demanded" then
      demandedCount := demandedCount + 1
      if !isV1 then
        fs := fs.push {
          key := mkKey "disposition" [anchorForControl r.id]
          msg := s!"{r.id}: demanded row has release '{r.release}' (expected v1 or all)"
        }
      if r.kind == "code" then
        if !ctrlById.contains r.id then
          fs := fs.push {
            key := mkKey "unregistered" [anchorForControl r.id]
            msg := s!"{r.id}: demanded code control has no entry in CONTROLS report"
          }
        else if let some c := ctrlById[r.id]? then
          if !c.checks.isEmpty && c.checks.all (fun ck => deferredChecks.any (fun n => V1.Release.patternMatches n ck)) then
            fs := fs.push {
              key := mkKey "disposition" [anchorForControl r.id]
              msg := s!"{r.id}: demanded by the pinned registry, but every check ({String.intercalate ", " c.checks.toList}) belongs to a book-II condition ({V1.Release.deferNote}): mark it not demanded for release v1"
            }
          -- R603.14: the pinned registry demands this row, so the report must hold it as a v1 control. An entry that
          -- declares another release would leave its presence, review and calls unjudged (each check skips one).
          if c.release != "v1" && c.release != "all" then
            fs := fs.push {
              key := mkKey "scope_differs" ["controls"]
              msg := s!"{r.id}: demanded by the pinned registry, but its controls report entry declares release '{c.release}', so its presence, review and calls would go unjudged (R603.14)"
            }
    else if disp == "folded" then
      if r.foldInto.isEmpty then
        fs := fs.push {
          key := mkKey "fold_unbound" [anchorForControl r.id]
          msg := s!"{r.id}: folded row names no fold_into owner"
        }
        continue
      if r.foldClass == "B route" || r.foldClass == "A check" then
        let owners := foldOwners.getD r.id #[]
        if owners.isEmpty then
          fs := fs.push {
            key := mkKey "fold_unbound" [anchorForControl r.id]
            msg := s!"{r.id}: folded ({r.foldClass}) into {String.intercalate "/" r.foldInto.toList}, but no control lists it in folds"
          }
        else if owners.size == 1 then
          let ownerId := owners[0]!
          if !r.foldInto.contains ownerId then
            fs := fs.push {
              key := mkKey "fold_unbound" [anchorForControl r.id]
              msg := s!"{r.id}: claimed by {ownerId}, but registry fold_into names {String.intercalate "/" r.foldInto.toList}"
            }
          else match ctrlById[ownerId]? with
            | none =>
              fs := fs.push {
                key := mkKey "fold_unbound" [anchorForControl r.id]
                msg := s!"{r.id}: fold owner {ownerId} is absent"
              }
            | some owner =>
              if !owner.hasSubstantiveRoute || owner.substantiveKeys.isEmpty ||
                 owner.substantiveKeys.any isPrerequisiteFindingKey then
                fs := fs.push {
                  key := mkKey "fold_unbound" [anchorForControl r.id]
                  msg := s!"{r.id}: fold owner {ownerId} lacks substantive route/plant coverage"
                }
      else if r.foldClass == "reader" || r.foldClass == "process reader" then
        let hasRegisteredTarget := r.foldInto.any ctrlById.contains
        if !hasRegisteredTarget then
          fs := fs.push {
            key := mkKey "fold_unbound" [anchorForControl r.id]
            msg := s!"{r.id}: reader fold targets absent control(s) {String.intercalate "/" r.foldInto.toList}"
          }
        else if checkReaderFolds && !rubricBoundIds.contains r.id then
          fs := fs.push {
            key := mkKey "fold_unbound" [anchorForControl r.id]
            msg := s!"{r.id}: {r.foldClass} fold is named by no rubric item"
          }
      else
        fs := fs.push {
          key := mkKey "disposition" [anchorForControl r.id]
          msg := s!"{r.id}: folded row has invalid fold_class '{r.foldClass}'"
        }

  if let some wantCount := expectedDemandedCount? then
    if demandedCount != wantCount then
      fs := fs.push {
        key := mkKey "scope_differs" ["controls"]
        msg := s!"registry demanded count is {demandedCount}, expected pinned {wantCount} (R603.14)"
      }
      fs := fs.push {
        key := mkKey "disposition" ["registry"]
        msg := s!"registry demanded count is {demandedCount}, expected pinned {wantCount}"
      }
  return fs

/-- R765.7 (carry-x23, `V1/Carry.lean`): the releases whose controls must be PRESENT and called in a release run: `v1`,
    `all`, and `after-tag` (a control carried past the tag is spared its review only, never its presence or calls). -/
def releaseRuns (release : String) : Bool :=
  release == "v1" || release == "all" || release == V1.Carry.carryRelease

/-- R765.7 (carry-x23): the carry list (the report's `after-tag` controls) and the registry's carry marks name the same
    controls. A carried control needs its registry row at `release = mark = "after-tag"`, `v1_disposition = "marked"`,
    `mark_by = "R765.7"`; a registry row with any of those carry marks needs a control of the report carried past the
    tag. Either difference is a `disposition` finding (X21): the list and the registry move together or not at all. -/
def carryMarkFindings (rows : Array RegistryRow) (ctrls : Array ControlRecordInfo) : Array Finding := Id.run do
  let mut fs : Array Finding := #[]
  let cr := V1.Carry.carryRelease
  let markBy := fun (r : RegistryRow) => r.columns[16]?.getD ""
  for c in ctrls do
    if c.release != cr then continue
    match rows.find? (·.id == c.id) with
    | none =>
      fs := fs.push {
        key := mkKey "disposition" [anchorForControl c.id]
        msg := s!"{c.id}: carried past the tag (release '{cr}'), but REGISTRY.toml has no row that marks it ({V1.Carry.carryRuling})"
      }
    | some r =>
      if !(r.release == cr && r.v1Disposition == "marked" && r.mark == cr && markBy r == V1.Carry.carryRuling) then
        fs := fs.push {
          key := mkKey "disposition" [anchorForControl c.id]
          msg := s!"{c.id}: carried past the tag, but its REGISTRY.toml row has release '{r.release}', v1_disposition '{r.v1Disposition}', mark '{r.mark}', mark_by '{markBy r}' (a carry wants '{cr}', 'marked', '{cr}', '{V1.Carry.carryRuling}')"
        }
  for r in rows do
    if !(r.release == cr || r.mark == cr || markBy r == V1.Carry.carryRuling) then continue
    match ctrls.find? (·.id == r.id) with
    | none =>
      fs := fs.push {
        key := mkKey "disposition" [anchorForControl r.id]
        msg := s!"{r.id}: REGISTRY.toml marks it carried past the tag, but the controls report has no control {r.id}"
      }
    | some c =>
      if c.release != cr then
        fs := fs.push {
          key := mkKey "disposition" [anchorForControl r.id]
          msg := s!"{r.id}: REGISTRY.toml marks it carried past the tag, but the controls report holds it at release '{c.release}' (not on the carry list)"
        }
  return fs

/-- R765.7 (carry-x23): every `after-tag` control in a controls report must be uniquely named on `es` (`V1/CarryList.lean`)
    with `R765.7` and a reason of record, and no report entry may hold an unknown release spelling. In production
    (`checkReverse = true`), every entry on `es` must also be valid, unique and present at `after-tag`. -/
def carryListFindings (es : Array V1.Carry.Entry) (ctrls : Array ControlRecordInfo)
    (checkReverse : Bool := true) : Array Finding := Id.run do
  let mut fs : Array Finding := #[]
  let cr := V1.Carry.carryRelease
  for c in ctrls do
    if c.release == cr then
      if (V1.Carry.validEntry? es c.id).isNone then
        fs := fs.push {
          key := mkKey "disposition" [anchorForControl c.id]
          msg := s!"{c.id}: controls report holds release '{cr}', but {c.id} is not uniquely listed on V1/CarryList.lean with {V1.Carry.carryRuling} and a reason of record"
        }
    else if (checkReverse || !c.release.isEmpty) && !V1.Carry.rawReleases.contains c.release then
      fs := fs.push {
        key := mkKey "disposition" [anchorForControl c.id]
        msg := s!"{c.id}: controls report holds unknown release '{c.release}'"
      }
  if checkReverse then
    let mut seen : Array String := #[]
    for e in es do
      if seen.contains e.id then
        fs := fs.push {
          key := mkKey "disposition" [anchorForControl e.id]
          msg := s!"{e.id}: named twice on V1/CarryList.lean"
        }
        continue
      seen := seen.push e.id
      if e.ruling != V1.Carry.carryRuling || !V1.Carry.reasons.contains e.reason then
        fs := fs.push {
          key := mkKey "disposition" [anchorForControl e.id]
          msg := s!"{e.id}: V1/CarryList.lean entry has invalid ruling '{e.ruling}' or reason of record"
        }
      match ctrls.find? (·.id == e.id) with
      | none =>
        fs := fs.push {
          key := mkKey "disposition" [anchorForControl e.id]
          msg := s!"{e.id}: listed on V1/CarryList.lean ({V1.Carry.carryRuling}), but absent from the controls report"
        }
      | some c =>
        if c.release != cr then
          fs := fs.push {
            key := mkKey "disposition" [anchorForControl e.id]
            msg := s!"{e.id}: listed on V1/CarryList.lean ({V1.Carry.carryRuling}), but the controls report holds it at release '{c.release}'"
          }
  return fs

/-- Pure B-107 independent review gate over P05's `REVIEWED.tsv` rows. A row is an independent review only when its
    reviewer is a recorded identity in P05's form (`P05.identity`, `family/model`) other than the control's author
    (gofaster8 relforms, U5): an empty reviewer (a five-column row) or a free-text one is no independent review.
    R765.7 (carry-x23): a control carried past the tag (release `after-tag`) needs no review here; one that holds a valid
    review on its current bytes is refused (`disposition`, X21): its carry is not needed and must leave the list. -/
def reviewFindings (ctrls : Array ControlRecordInfo) (reviewed : Array ReviewRow)
    (carry : Array V1.Carry.Entry := V1.Carry.entries) : Array Finding := Id.run do
  let mut fs : Array Finding := #[]
  for c in ctrls do
    if c.release == V1.Carry.carryRelease then
      if (V1.Carry.validEntry? carry c.id).isSome then
        let authorNorm := (trimStr c.author).toLower
        let valid := isHexLower64 c.sourceSha256 && !(trimStr c.source).isEmpty &&
          V1.Controls.P05.identity authorNorm && reviewed.any fun r =>
            r.path == c.source && r.sha256 == c.sourceSha256 && V1.Controls.P05.identity (trimStr r.reviewer) &&
            (trimStr r.reviewer).toLower != authorNorm && (r.verdict == "PASS" || r.verdict == "FIXED")
        if valid then
          fs := fs.push {
            key := mkKey "disposition" [anchorForControl c.id]
            msg := s!"{c.id}: carried past the tag ({V1.Carry.carryRuling}), but {c.source} ({String.ofList (c.sourceSha256.toList.take 12)}) holds a valid review by another reviewer: the carry is not needed (take {c.id} off the carry list)"
          }
        continue
    if c.release != "v1" && c.release != "all" && c.release != V1.Carry.carryRelease then continue
    let anch := anchorForControl c.id
    if (trimStr c.source).isEmpty || (trimStr c.author).isEmpty || !isHexLower64 c.sourceSha256 then
      fs := fs.push {
        key := mkKey "unreviewed" [anch]
        msg := s!"{c.id}: missing control source, author, or current source sha256"
      }
      continue
    let matching := reviewed.filter fun r => r.path == c.source && r.sha256 == c.sourceSha256
    if matching.isEmpty then
      fs := fs.push {
        key := mkKey "unreviewed" [anch]
        msg := s!"{c.id}: current bytes of {c.source} ({String.ofList (c.sourceSha256.toList.take 12)}) have no REVIEWED.tsv row"
      }
      continue
    let authorNorm := (trimStr c.author).toLower
    let indep := matching.filter fun r =>
      V1.Controls.P05.identity (trimStr r.reviewer) && (trimStr r.reviewer).toLower != authorNorm
    if indep.isEmpty then
      fs := fs.push {
        key := mkKey "review_not_independent" [anch]
        msg := s!"{c.id}: no review of {c.source} by a recorded reviewer (family/model) other than its author ({c.author})"
      }
      continue
    let passed := indep.filter fun r => r.verdict == "PASS" || r.verdict == "FIXED"
    if passed.isEmpty then
      let got := String.intercalate ", " (indep.map (·.verdict)).toList
      fs := fs.push {
        key := mkKey "review_not_passed" [anch]
        msg := s!"{c.id}: independent review verdict is not PASS or FIXED (got: {got})"
      }
  return fs

/-- Finalize actual-call coverage against the engine's invocation log (B-107 part 7).
    Never treats missing log data or an incomplete preflight report as pass. -/
def finalizeCallCoverage (rep : ControlsReport) (callLog? : Option (Array (String × String))) :
    Except Finding (ControlsReport × Array Finding) := do
  let (finalRep, called) ← match callLog? with
    | some log =>
      if !(log.any (·.1 == "release_gate")) then
        throw {
          key := mkKey "controls_incomplete" ["controls"]
          msg := "actual invocation log does not record entry to release_gate"
        }
      let cs := dedupSorted (log.map (·.1))
      pure ({ rep with callCoverageComplete := true, calledChecks := cs }, cs)
    | none =>
      if !rep.callCoverageComplete then
        throw {
          key := mkKey "controls_incomplete" ["controls"]
          msg := "preflight controls report has incomplete call coverage (no actual invocation log)"
        }
      let cs := dedupSorted rep.calledChecks
      if !cs.contains "release_gate" then
        throw {
          key := mkKey "controls_incomplete" ["controls"]
          msg := "controls report call coverage does not include release_gate"
        }
      pure ({ rep with calledChecks := cs }, cs)
  let mut fs : Array Finding := #[]
  for e in finalRep.entries do
    if releaseRuns e.release && e.status == "PRESENT" then
      for chk in e.checks do
        if !called.contains chk then
          fs := fs.push {
            key := mkKey "never_called" [anchorForControl e.id]
            msg := s!"{e.id}: check '{chk}' was never invoked during chain evaluation"
          }
  return (finalRep, fs)

/-- Canonical cycle-free digest of a finalized `ControlsReport` (excludes run timestamps). -/
def canonicalControlsSha256 (rep : ControlsReport) : String := Id.run do
  let sortedEntries := rep.entries.qsort (fun a b => a.id < b.id)
  let mut buf := "stoicheia.controls-digest/1\n"
  buf := buf ++ s!"v1_sha256={rep.v1Sha256}\n"
  buf := buf ++ s!"links_sha256={rep.linksSha256}\n"
  buf := buf ++ s!"registry_sha256={rep.registrySha256}\n"
  buf := buf ++ s!"call_coverage_complete={if rep.callCoverageComplete then "true" else "false"}\n"
  buf := buf ++ s!"called_checks={String.intercalate "," (dedupSorted rep.calledChecks).toList}\n"
  for e in sortedEntries do
    let chks := String.intercalate "," (dedupSorted e.checks).toList
    let keys := String.intercalate "," (dedupSorted e.substantiveKeys).toList
    let flds := String.intercalate "," (dedupSorted e.folds).toList
    buf := buf ++ s!"control|{e.id}|{e.release}|{e.status}|{chks}|{keys}|{flds}\n"
  return sha256Hex buf.toUTF8

/-! ### 6. Checker digest (`IO.appPath` only), source inventory, chain projection, and receipts -/

/-- Compute `(v1_sha256, links_sha256)` strictly from the installed checker root (`IO.appPath`),
    never from `cwd` and never from `inp.tree` (GATE-B rule 1). -/
def computeCheckerDigests : IO (Except Finding (String × String)) := do
  let some root ← checkerInstallRoot?
    | return .error (inputUnreadable "checker" "cannot locate installed checker root from IO.appPath")
  let mut rels : Array String := #[]
  for f in #["Main.lean", "V1.lean", "Base.lean", "Links.lean", "chain/CONTROLS.toml", "chain/LINKS.toml",
             "chain/REGISTRY.sha256"] do
    if ← isRegularFile (root / f) then
      rels := rels.push f
  for sub in #["V1", "Base", "Links", "Fidelity", "Verify"] do
    if ← isPathDir (root / sub) then
      -- r88 F6: the walk, like each read below, cannot throw past the result.
      let subFiles ← try walkRegularFiles (root / sub) defaultSkipDirs catch e =>
        return .error (inputUnreadable "checker" s!"cannot list checker folder {sub}: {e}")
      for rel in subFiles do
        if rel.endsWith ".lean" then
          rels := rels.push s!"{sub}/{rel}"
  let sorted := dedupSorted rels
  if sorted.isEmpty then
    return .error (inputUnreadable "checker" "installed checker root holds no Lean sources or maps")
  let mut manifest := ""
  for rel in sorted do
    let bytes ← try IO.FS.readBinFile (root / rel) catch e =>
      return .error (inputUnreadable "checker" s!"cannot read checker file {rel}: {e}")
    manifest := manifest ++ sha256Hex bytes ++ "  " ++ rel ++ "\n"
  let linksPath := root / "chain/LINKS.toml"
  let linksBytes ← try IO.FS.readBinFile linksPath catch e =>
    return .error (inputUnreadable "checker" s!"cannot read checker chain/LINKS.toml: {e}")
  return .ok (sha256Hex manifest.toUTF8, sha256Hex linksBytes)

/-- The registry pin of the running checker (B-107 parts 3-4; R603.14): `chain/REGISTRY.sha256` beside the maps of
    the installed checker (P08 reads the same file), found only through `IO.appPath` (GATE-B rule 1). The demanded
    set is read from the registry; this pin is what holds that set to the one the owner ruled, not just its count. -/
def checkerRegistryPin : IO (Except Finding String) := do
  let anchor := "checker/chain/REGISTRY.sha256"
  let some root ← checkerInstallRoot?
    | return .error (inputUnreadable "checker" "cannot locate installed checker root from IO.appPath")
  let p := root / "chain/REGISTRY.sha256"
  if !(← isRegularFile p) then
    return .error (inputMissing anchor "the installed checker carries no registry pin (chain/REGISTRY.sha256)")
  match ← readUtf8File p with
  | .error e => return .error (inputUnreadable anchor s!"cannot read the registry pin: {e}")
  | .ok s => return .ok (trimStr s)

structure NodeOutcome where
  node : String
  isGreen : Bool
  isTimeout : Bool := false
  cause : String := ""
  deriving Repr, BEq, Inhabited

structure EdgeOutcome where
  id : String
  check : String
  toNode : String
  status : String -- "pass" | "fail" | "missing" | "timeout" | "not evaluated"
  deriving Repr, BEq, Inhabited

structure ReleaseFacts where
  /-- Book-II deferral: set by the engine only in production release runs; fixture shims never set it. -/
  deferredEdgeIds : Array String := #[]
  nodes? : Option (Array NodeOutcome) := none
  edges? : Option (Array EdgeOutcome) := none
  controlsReport? : Option ControlsReport := none
  callLog? : Option (Array (String × String)) := none
  v1Digest? : Option String := none
  linksDigest? : Option String := none
  /-- I1 step 36 (R647.1, 25 Nov 2026: B-26 out of v1's scope, A-37 and A-38 in; 82 demanded): no literal count. The
      demanded set is the registry the running checker pins (`chain/REGISTRY.sha256`, N1 review hole 2), so a count
      would only repeat it and fall behind the next ruling; a caller may still give one. -/
  expectedDemandedCount? : Option Nat := none
  requiredPrivateEdges? : Option (Array String) := none
  /-- The registry pin, when the engine supplies it; else, in production, the installed checker's
      (`checkerRegistryPin`), and in a fixture its `.v1-inputs/checker-registry-sha256.txt` only (r88 F7: a missing or
      unreadable shim, and r95 F7: an empty or malformed one, is an input finding, never the installed checker's pin). -/
  registryPin? : Option String := none
  deriving Inhabited

/-- The act set (R665.25, R774.6): the five time-bound packet files written AFTER the decision and the owner's word.
    B-04 wants the tag ruleset export observed at `--at`; B-05 and B-24 want the pre-tag ruleset reads inside the
    policy window before `--at`, and the pre-tag event that `cutover/EVENTS.jsonl` gains. Those controls judge them
    in the release run; every edge that reads them ends at `release:v1`, outside the chain digest. -/
def actTimePaths : Array String := #[
  "evidence/release/ruleset-tags.json",
  "evidence/rulesets/public-tags.pretag.json",
  "evidence/rulesets/public-main.pretag.json",
  "evidence/rulesets/public-list.pretag.json",
  "evidence/cutover/EVENTS.jsonl"
]

/-- What the decision's source inventory leaves out: the decision, the owner's word, and the act set. -/
def authorizationExcludedPaths : Array String := #[
  "evidence/release/DECISION.toml",
  "evidence/release/OWNER-WORD.toml"
] ++ actTimePaths

private partial def walkPacketDigests (root : System.FilePath) (rel anchorPrefix : String)
    (exclude : Array String) (acc : Array (String × String)) :
    IO (Except Finding (Array (String × String))) := do
  let dir := if rel.isEmpty then root else root / rel
  let entries ← try dir.readDir catch e =>
    return .error (inputUnreadable anchorPrefix s!"cannot read {anchorPrefix}: {e}")
  let mut out := acc
  -- r88 F9: the listing is walked in name order, so the first invalid or unreadable entry the walk reports (it stops
  -- there) is the same whatever order the file system lists a folder in.
  for entry in entries.qsort (fun a b => a.fileName < b.fileName) do
    let name := entry.fileName
    let childRel := if rel.isEmpty then name else rel ++ "/" ++ name
    let anchor := s!"{anchorPrefix}/{childRel}"
    let m ← try entry.path.symlinkMetadata catch e =>
      return .error (inputUnreadable (safePathAnchor anchor) s!"cannot stat {anchor}: {e}")
    match m.type with
    | .dir =>
      match ← walkPacketDigests root childRel anchorPrefix exclude out with
      | .ok next => out := next
      | .error f => return .error f
    | .file =>
      if !exclude.contains anchor then
        let bytes ← try IO.FS.readBinFile entry.path catch e =>
          return .error (inputUnreadable (safePathAnchor anchor) s!"cannot read {anchor}: {e}")
        out := out.push (anchor, sha256Hex bytes)
    | _ => return .error (inputUnreadable (safePathAnchor anchor) s!"symlink or special file refused: {anchor}")
  return .ok out

/-- Complete sorted `(path, sha256)` source-input inventory over `--evidence` (excluding ONLY
    `evidence/release/DECISION.toml`, `evidence/release/OWNER-WORD.toml` and the five `actTimePaths`) and `--policy`.
    `PRIVATE-RUN.toml` is NEVER excluded. -/
def collectSourceInventory (inp : CoreIn) : IO (Except (Array Finding) (Array (String × String))) := do
  let mut errs : Array Finding := #[]
  let mut items : Array (String × String) := #[]
  match inp.evidence? with
  | none => errs := errs.push (inputMissing "--evidence" "missing --evidence directory")
  | some ed =>
    match ← walkPacketDigests ed "" "evidence" authorizationExcludedPaths #[] with
    | .ok xs => items := items ++ xs
    | .error f => errs := errs.push f
  match inp.policy? with
  | none => errs := errs.push (inputMissing "--policy" "missing --policy directory")
  | some pd =>
    match ← walkPacketDigests pd "" "policy" #[] #[] with
    | .ok xs => items := items ++ xs
    | .error f => errs := errs.push f
  if !errs.isEmpty then return .error errs
  return .ok (items.qsort (fun a b => a.1 < b.1))

/-- Canonical cycle-free digest of non-authorization chain outcomes and source inventory.
    Excludes `release:v1`, `release_gate`, `DECISION.toml`, `OWNER-WORD.toml` and the act set (`actTimePaths`). -/
def canonicalChainSha256 (nodes : Array NodeOutcome) (edges : Array EdgeOutcome)
    (sourceInventory : Array (String × String)) : String := Id.run do
  let nonAuthNodes := (nodes.filter (·.node != "release:v1")).qsort (fun a b => a.node < b.node)
  let nonAuthEdges := (edges.filter (fun e => e.id != "release_gate" && e.toNode != "release:v1")).qsort
    (fun a b => if a.id != b.id then a.id < b.id else a.toNode < b.toNode)
  let sortedInv := sourceInventory.qsort (fun a b => a.1 < b.1)
  let mut buf := "stoicheia.chain-digest/1\n"
  for n in nonAuthNodes do
    let st := if n.isGreen then "green" else if n.isTimeout then "timeout" else "red"
    buf := buf ++ s!"node|{n.node}|{st}\n"
  for e in nonAuthEdges do
    buf := buf ++ s!"edge|{e.id}|{e.check}|{e.toNode}|{e.status}\n"
  for (p, h) in sortedInv do
    buf := buf ++ s!"input|{p}|{h}\n"
  return sha256Hex buf.toUTF8

/-! ### 7. `OWNER-WORD.toml`, `DECISION.toml`, and `PRIVATE-RUN.toml` parsers and producers -/

/-- Valid owner ruling id: `R` followed by 3 or more digits, with optional `.<digits>` (refuses `R0`, `R12`). -/
def isValidOwnerRulingId (s : String) : Bool :=
  if !s.startsWith "R" then false
  else
    let rest := String.ofList (s.toList.drop 1)
    match rest.splitOn "." with
    | [main] => main.length >= 3 && main.toList.all Char.isDigit
    | [main, sub] => main.length >= 3 && main.toList.all Char.isDigit && !sub.isEmpty && sub.toList.all Char.isDigit
    | _ => false

/-- Dry-run / placeholder owner word guard (GF-10B Q3; `refs/RESULTS.txt` placeholder case). -/
def isPlaceholderOrDryRun (tag ruling owner words : String) : Bool :=
  let hasMarker := fun (s : String) =>
    let up := s.toUpper
    containsSub up "PLACEHOLDER" || containsSub up "DRYRUN"
  ruling == "R0" || !isValidOwnerRulingId ruling ||
    hasMarker tag || hasMarker ruling || hasMarker owner || hasMarker words

def isPendingWord (tag owner words : String) : Bool :=
  let hasP := fun (s : String) =>
    let up := s.toUpper
    containsSub up "PENDING" || containsSub up "TODO"
  hasP tag || hasP owner || hasP words

structure OwnerWord where
  tag : String
  treeSha256 : String
  ruling : String
  givenAt : String
  givenAtInst : Instant
  owner : String
  words : String
  controlsSha256 : String
  decisionSha256 : String
  /-- The tag's ref, when the word names one; B-06 judges it (`refs/tags/<tag>`), X10 does not. -/
  ref? : Option String := none
  deriving Repr, BEq, Inhabited

/-- `evidence/release/OWNER-WORD.toml`, the release's one owner-word file (R664.11): X10 binds it here, B-04
    (`tag_path`) reads it through this parser, and B-06 (`tag_name`) reads its `tag`, `given_at` and `ref`. The keys
    are exactly `tag`, `tree_sha256`, `ruling`, `given_at`, `owner`, `words`, `controls_sha256` and `decision_sha256`,
    and an optional `ref` (a non-empty single-line string when present); any other key is malformed. -/
def parseOwnerWordToml (anchor : String) (txt : String) : Except Finding OwnerWord := do
  let doc ← parseTomlStrict anchor txt
  checkAllowedKeys anchor doc
    #["tag", "tree_sha256", "ruling", "given_at", "owner", "words", "controls_sha256", "decision_sha256", "ref"]
  let tag ← reqNonEmptySingleLine anchor doc "tag"
  if tag.any Char.isWhitespace then
    throw (inputMalformed anchor s!"{anchor}: tag '{tag}' must not contain whitespace")
  let treeSha256 ← reqHex64 anchor doc "tree_sha256"
  let ruling ← reqNonEmptySingleLine anchor doc "ruling"
  let (givenAt, givenAtInst) ← reqRfc3339 anchor doc "given_at"
  let owner ← reqNonEmptyStr anchor doc "owner"
  let words ← reqNonEmptyStr anchor doc "words"
  let controlsSha256 ← reqHex64 anchor doc "controls_sha256"
  let decisionSha256 ← reqHex64 anchor doc "decision_sha256"
  let ref? ← if (valField? doc "ref").isSome then some <$> reqNonEmptySingleLine anchor doc "ref" else pure none
  return { tag, treeSha256, ruling, givenAt, givenAtInst, owner, words, controlsSha256, decisionSha256, ref? }

structure DecisionPayload where
  evaluator : String
  v1Sha256 : String
  treeSha256 : String
  controlsSha256 : String
  controlsProvedAt : String
  controlsProvedAtInst : Instant
  chainSha256 : String
  decidedAt : String
  decidedAtInst : Instant
  inputs : Array (String × String)
  rawBytesSha : String
  deriving Repr, BEq, Inhabited

def parseDecisionToml (anchor : String) (txt : String) (rawBytes : ByteArray) :
    Except Finding DecisionPayload := do
  let doc ← parseTomlStrict anchor txt
  checkAllowedKeys anchor doc #[
    "evaluator", "v1_sha256", "tree_sha256", "controls_sha256", "controls_proved_at",
    "chain_sha256", "decided_at", "inputs"
  ]
  let evaluator ← reqNonEmptySingleLine anchor doc "evaluator"
  let v1Sha256 ← reqHex64 anchor doc "v1_sha256"
  let treeSha256 ← reqHex64 anchor doc "tree_sha256"
  let controlsSha256 ← reqHex64 anchor doc "controls_sha256"
  let (controlsProvedAt, controlsProvedAtInst) ← reqRfc3339 anchor doc "controls_proved_at"
  let chainSha256 ← reqHex64 anchor doc "chain_sha256"
  let (decidedAt, decidedAtInst) ← reqRfc3339 anchor doc "decided_at"
  let some invVals := valField? doc "inputs" >>= valList?
    | throw (inputMalformed anchor s!"{anchor}: missing [[inputs]] array")
  if invVals.isEmpty then
    throw (inputMalformed anchor s!"{anchor}: [[inputs]] inventory must not be empty")
  let mut inputs : Array (String × String) := #[]
  let mut prevPath? : Option String := none
  for iv in invVals do
    checkAllowedKeys anchor iv #["path", "sha256"]
    let p ← reqNonEmptySingleLine anchor iv "path"
    let h ← reqHex64 anchor iv "sha256"
    if let some prev := prevPath? then
      if !(prev < p) then
        throw (inputMalformed anchor s!"{anchor}: [[inputs]] must be strictly sorted without duplicates ('{prev}' >= '{p}')")
    prevPath? := some p
    inputs := inputs.push (p, h)
  return {
    evaluator, v1Sha256, treeSha256, controlsSha256, controlsProvedAt, controlsProvedAtInst,
    chainSha256, decidedAt, decidedAtInst, inputs, rawBytesSha := sha256Hex rawBytes
  }

/-- Render an immutable `DECISION.toml` rehearsal payload (written outside the input packet). -/
def prepareDecisionToml (v1Sha256 treeSha256 controlsSha256 controlsProvedAt chainSha256 decidedAt : String)
    (sourceInventory : Array (String × String)) : String := Id.run do
  let sorted := sourceInventory.qsort (fun a b => a.1 < b.1)
  let mut out := s!"evaluator = \"v1\"\n"
  out := out ++ s!"v1_sha256 = {tomlEscape v1Sha256}\n"
  out := out ++ s!"tree_sha256 = {tomlEscape treeSha256}\n"
  out := out ++ s!"controls_sha256 = {tomlEscape controlsSha256}\n"
  out := out ++ s!"controls_proved_at = {tomlEscape controlsProvedAt}\n"
  out := out ++ s!"chain_sha256 = {tomlEscape chainSha256}\n"
  out := out ++ s!"decided_at = {tomlEscape decidedAt}\n"
  for (p, h) in sorted do
    out := out ++ s!"\n[[inputs]]\npath = {tomlEscape p}\nsha256 = {tomlEscape h}\n"
  return out

structure PrivateRunReceipt where
  schema : String
  phase : String
  releaseAuthorized : Bool
  evaluator : String
  v1Sha256 : String
  linksSha256 : String
  privateTreeSha256 : String
  cutManifestSha256 : String
  inputs : Array (String × String)
  results : Array EdgeOutcome
  deriving Repr, BEq, Inhabited

def privateRunSchema : String := "stoicheia.private-run/1"

def parsePrivateRunToml (anchor : String) (txt : String) : Except Finding PrivateRunReceipt := do
  let doc ← parseTomlStrict anchor txt
  checkAllowedKeys anchor doc #[
    "schema", "phase", "release_authorized", "evaluator", "v1_sha256", "links_sha256",
    "private_tree_sha256", "cut_manifest_sha256", "inputs", "results"
  ]
  let schema ← reqNonEmptySingleLine anchor doc "schema"
  if schema != privateRunSchema then
    throw (inputMalformed anchor s!"{anchor}: schema '{schema}', expected '{privateRunSchema}'")
  let phase ← reqNonEmptySingleLine anchor doc "phase"
  let some releaseAuthorized := valFieldBool? doc "release_authorized"
    | throw (inputMalformed anchor s!"{anchor}: missing boolean 'release_authorized'")
  let evaluator ← reqNonEmptySingleLine anchor doc "evaluator"
  let v1Sha256 ← reqHex64 anchor doc "v1_sha256"
  let linksSha256 ← reqHex64 anchor doc "links_sha256"
  let privateTreeSha256 ← reqHex64 anchor doc "private_tree_sha256"
  let cutManifestSha256 ← reqHex64 anchor doc "cut_manifest_sha256"
  let some invVals := valField? doc "inputs" >>= valList?
    | throw (inputMalformed anchor s!"{anchor}: missing [[inputs]] array")
  if invVals.isEmpty then
    throw (inputMalformed anchor s!"{anchor}: [[inputs]] must not be empty")
  let mut inputs : Array (String × String) := #[]
  for iv in invVals do
    checkAllowedKeys anchor iv #["path", "sha256"]
    let p ← reqNonEmptySingleLine anchor iv "path"
    let h ← reqHex64 anchor iv "sha256"
    inputs := inputs.push (p, h)
  let some resVals := valField? doc "results" >>= valList?
    | throw (inputMalformed anchor s!"{anchor}: missing [[results]] array")
  if resVals.isEmpty then
    throw (inputMalformed anchor s!"{anchor}: [[results]] must not be empty")
  let mut results : Array EdgeOutcome := #[]
  for rv in resVals do
    checkAllowedKeys anchor rv #["edge", "check", "target", "status"]
    let edge ← reqNonEmptySingleLine anchor rv "edge"
    let check ← reqNonEmptySingleLine anchor rv "check"
    let target ← reqNonEmptySingleLine anchor rv "target"
    let status ← reqNonEmptySingleLine anchor rv "status"
    results := results.push { id := edge, check, toNode := target, status }
  return {
    schema, phase, releaseAuthorized, evaluator, v1Sha256, linksSha256,
    privateTreeSha256, cutManifestSha256, inputs, results
  }

/-- Produce a non-authorizing `PRIVATE-RUN.toml` receipt during the private preparation phase.
    Refuses if any required private prerequisite is absent, if any result is not pass (only the plain fail of a check
    the engine defers, a book-II check, is let through: `V1.Release.deferralExempts`), if the deferred list names
    anything but book-II checks, or if `PRIVATE-RUN.toml` appears in its own input list. Never authorizes
    `release:v1`. -/
def producePrivateRunToml (v1Sha256 linksSha256 privateTreeSha256 cutManifestSha256 : String)
    (privateInputs : Array (String × String)) (results : Array EdgeOutcome)
    (requiredPrivateEdges : Array String) (deferredEdgeIds : Array String := #[]) : Except Finding String := do
  if privateInputs.isEmpty then
    throw (inputEmpty "evidence/release/PRIVATE-RUN.toml" "private preparation requires evaluated inputs")
  for (p, _) in privateInputs do
    if p == "evidence/release/PRIVATE-RUN.toml" || p.endsWith "/PRIVATE-RUN.toml" then
      throw { key := mkKey "red" ["private_run"],
              msg := "private preparation may not feed PRIVATE-RUN.toml back into its own inputs" }
  if requiredPrivateEdges.isEmpty then
    throw { key := mkKey "red" ["private_run"],
            msg := "required private prerequisite edge list cannot be empty" }
  for d in deferredEdgeIds do
    if !((V1.Release.deferredCheckNames V1.Release.conditions).any (fun n => V1.Release.patternMatches n d)) then
      throw { key := mkKey "red" ["private_run"],
              msg := s!"private preparation may not defer '{d}': it is not a check of a book-II condition" }
  for reqId in requiredPrivateEdges do
    let matched := results.filter (·.id == reqId)
    if matched.isEmpty then
      throw { key := mkKey "red" ["private_run"],
              msg := s!"private preparation missing required prerequisite edge '{reqId}'" }
    for r in matched do
      if r.status != "pass" && !V1.Release.deferralExempts deferredEdgeIds r.id r.check r.toNode r.status then
        throw { key := mkKey "red" ["private_run"],
                msg := s!"private preparation prerequisite '{reqId}' has status '{r.status}' (must be pass)" }
  for r in results do
    if r.status != "pass" && !V1.Release.deferralExempts deferredEdgeIds r.id r.check r.toNode r.status then
      throw { key := mkKey "red" ["private_run"],
              msg := s!"private preparation edge '{r.id}' has status '{r.status}'" }
  let sortedInv := privateInputs.qsort (fun a b => a.1 < b.1)
  let sortedRes := results.qsort (fun a b => if a.id != b.id then a.id < b.id else a.toNode < b.toNode)
  let mut out := s!"schema = {tomlEscape privateRunSchema}\n"
  out := out ++ "phase = \"private-preparation\"\n"
  out := out ++ "release_authorized = false\n"
  out := out ++ "evaluator = \"v1\"\n"
  out := out ++ s!"v1_sha256 = {tomlEscape v1Sha256}\n"
  out := out ++ s!"links_sha256 = {tomlEscape linksSha256}\n"
  out := out ++ s!"private_tree_sha256 = {tomlEscape privateTreeSha256}\n"
  out := out ++ s!"cut_manifest_sha256 = {tomlEscape cutManifestSha256}\n"
  for (p, h) in sortedInv do
    out := out ++ s!"\n[[inputs]]\npath = {tomlEscape p}\nsha256 = {tomlEscape h}\n"
  for r in sortedRes do
    out := out ++ s!"\n[[results]]\nedge = {tomlEscape r.id}\ncheck = {tomlEscape r.check}\ntarget = {tomlEscape r.toNode}\nstatus = {tomlEscape r.status}\n"
  return out

/-! ### 8. Fixture-only engine shims (NEVER read in production `!inp.fixtureMode`) -/

private def parseFixtureControlsReport (anchor : String) (txt : String) : Except Finding ControlsReport := do
  let doc ← parseTomlStrict anchor txt
  let v1Sha256 ← reqHex64 anchor doc "v1_sha256"
  let linksSha256 ← reqHex64 anchor doc "links_sha256"
  let registrySha256 ← reqHex64 anchor doc "registry_sha256"
  let (provedAt, _) ← reqRfc3339 anchor doc "proved_at"
  let some callCov := valFieldBool? doc "call_coverage_complete"
    | throw (inputMalformed anchor s!"{anchor}: missing boolean 'call_coverage_complete'")
  let some calledChecks := valStrList? (valField? doc "called_checks")
    | throw (inputMalformed anchor s!"{anchor}: 'called_checks' must be a list of strings")
  let some arr := valField? doc "control" >>= valList?
    | throw (inputMalformed anchor s!"{anchor}: missing [[control]] array")
  let mut entries : Array ControlRecordInfo := #[]
  for cv in arr do
    let id ← reqNonEmptySingleLine anchor cv "id"
    let release := (valFieldStr? cv "release").getD "v1"
    let status := (valFieldStr? cv "status").getD "ABSENT"
    let some folds := valStrList? (valField? cv "folds")
      | throw (inputMalformed anchor s!"{anchor}: {id}.folds must be a list of strings")
    let some checks := valStrList? (valField? cv "checks")
      | throw (inputMalformed anchor s!"{anchor}: {id}.checks must be a list of strings")
    let some subKeys := valStrList? (valField? cv "substantive_keys")
      | throw (inputMalformed anchor s!"{anchor}: {id}.substantive_keys must be a list of strings")
    let source := (valFieldStr? cv "source").getD ""
    let author := (valFieldStr? cv "author").getD ""
    let sourceSha256 := (valFieldStr? cv "source_sha256").getD ""
    let hasSub := (valFieldBool? cv "has_substantive_route").getD (!subKeys.isEmpty)
    let reason := (valFieldStr? cv "reason").getD ""
    entries := entries.push {
      id, release, status, folds, checks, substantiveKeys := subKeys,
      source, author, sourceSha256, hasSubstantiveRoute := hasSub, reason
    }
  return { v1Sha256, linksSha256, registrySha256, provedAt, entries, callCoverageComplete := callCov, calledChecks }

private def parseFixtureChainState (anchor : String) (txt : String) :
    Except Finding (Array NodeOutcome × Array EdgeOutcome) := do
  let doc ← parseTomlStrict anchor txt
  let some nVals := valField? doc "node" >>= valList?
    | throw (inputMalformed anchor s!"{anchor}: missing [[node]] array")
  let mut nodes : Array NodeOutcome := #[]
  for nv in nVals do
    let nd ← reqNonEmptySingleLine anchor nv "node"
    let some g := valFieldBool? nv "is_green"
      | throw (inputMalformed anchor s!"{anchor}: node '{nd}' missing boolean 'is_green'")
    let isTo := (valFieldBool? nv "is_timeout").getD false
    let cause := (valFieldStr? nv "cause").getD ""
    nodes := nodes.push { node := nd, isGreen := g, isTimeout := isTo, cause }
  let some eVals := valField? doc "edge" >>= valList?
    | throw (inputMalformed anchor s!"{anchor}: missing [[edge]] array")
  let mut edges : Array EdgeOutcome := #[]
  for ev in eVals do
    let id ← reqNonEmptySingleLine anchor ev "id"
    let check ← reqNonEmptySingleLine anchor ev "check"
    let toNode ← reqNonEmptySingleLine anchor ev "to"
    let status ← reqNonEmptySingleLine anchor ev "status"
    edges := edges.push { id, check, toNode, status }
  return (nodes, edges)

/-- The engine-report shims (`controls-report.toml`, `chain-state.toml`): fixture mode only. In production none is
    read (`.ok none`): the engine facts are absent, and the gate refuses on `report_absent`. In a fixture (r91 F5, as
    `readCheckerShim`): absent, `input_missing:.v1-inputs/<file>`; a symlink, folder or special file there, a path that
    cannot be examined, or bytes that cannot be read as UTF-8, `input_unreadable:.v1-inputs/<file>`; never
    `report_absent`, which names the engine's facts, not a fixture's missing input. -/
private def readFixtureShimText? (inp : CoreIn) (fileName : String) : IO (Except Finding (Option String)) := do
  if !inp.fixtureMode then return .ok none
  let anchor := s!".v1-inputs/{fileName}"
  let p := inp.tree / ".v1-inputs" / fileName
  let m? : Except IO.Error IO.FS.Metadata ← try
      let m ← p.symlinkMetadata
      pure (.ok m)
    catch e => pure (.error e)
  match m? with
  | .error (.noFileOrDirectory ..) =>
    return .error (inputMissing anchor s!"missing fixture shim {anchor} (the fixture's stand-in for the engine's report)")
  | .error e => return .error (inputUnreadable anchor s!"cannot examine fixture shim {anchor}: {e}")
  | .ok m =>
    if m.type != .file then
      return .error (inputUnreadable anchor s!"fixture shim {anchor} is not a regular file")
  match ← readUtf8File p with
  | .ok s => return .ok (some s)
  | .error e => return .error (inputUnreadable anchor s!"cannot read fixture shim {anchor}: {e}")

/-- r88 F7: a fixture's checker shim (`checker-v1-sha256.txt`, `checker-links-sha256.txt`,
    `checker-registry-sha256.txt`), one SHA-256 digest. The gate reads one in fixture mode only, for a digest the engine
    did not supply, and never falls back to the installed checker: a fixture is judged against the checker it names.
    Absent: `input_missing:.v1-inputs/<file>`; a symlink, folder or special file there, or bytes that cannot be read as
    UTF-8: `input_unreadable:.v1-inputs/<file>`. r95 F7: empty or whitespace only, `input_empty:.v1-inputs/<file>`;
    otherwise, unless it is exactly 64 lower-case hex digits once one final `\n` is dropped (no other trimming),
    `input_malformed:.v1-inputs/<file>`. A valid shim gives its 64 digits; a refused one gives no digest, so nothing is
    compared with it. -/
private def readCheckerShim (inp : CoreIn) (fileName : String) : IO (Except Finding String) := do
  let anchor := s!".v1-inputs/{fileName}"
  let p := inp.tree / ".v1-inputs" / fileName
  let m? : Except IO.Error IO.FS.Metadata ← try
      let m ← p.symlinkMetadata
      pure (.ok m)
    catch e => pure (.error e)
  match m? with
  | .error (.noFileOrDirectory ..) =>
    return .error (inputMissing anchor s!"missing fixture checker shim {anchor} (a fixture never falls back to the installed checker)")
  | .error e => return .error (inputUnreadable anchor s!"cannot examine fixture checker shim {anchor}: {e}")
  | .ok m =>
    if m.type != .file then
      return .error (inputUnreadable anchor s!"fixture checker shim {anchor} is not a regular file")
  match ← readUtf8File p with
  | .error e => return .error (inputUnreadable anchor s!"cannot read fixture checker shim {anchor}: {e}")
  | .ok s =>
    if (trimStr s).isEmpty then
      return .error (inputEmpty anchor s!"fixture checker shim {anchor} is empty or whitespace only: it names no checker digest")
    let digest := if s.endsWith "\n" then String.ofList s.toList.dropLast else s
    if !isHexLower64 digest then
      return .error (inputMalformed anchor
        s!"fixture checker shim {anchor} is not one SHA-256 digest (64 lower-case hex digits, then at most one newline): {s.length} characters")
    return .ok digest

/-! ### 9. `release_gate` core (X10 + B-107) -/

/-- Engine-ready `release_gate` core taking optional engine-supplied `ReleaseFacts`
    (`nodes?`/`edges?` from `chainSoFar?`, `controlsReport?`, `callLog?`, `v1Digest?`).
    In production (`!inp.fixtureMode`), `.v1-inputs/` shims are NEVER consulted; absent engine facts fail closed.
    An upstream node left unchecked by a timeout, or a control the controls proof left `UNRUN`, is a timeout of this
    core (`CoreOut.timeouts`; INTERFACE part 3: a timeout is never a finding and never makes a control absent), never
    `red:<node>` or `absent:<id>`. -/
def releaseGateCoreWith (inp : CoreIn) (facts : ReleaseFacts) : IO CoreOut := do
  let mut fs : Array Finding := #[]
  let mut tos : Array StepTimeout := #[]

  -- 1. Release selector check
  if inp.release != "v1" then
    fs := fs.push { key := mkKey "scope_differs" ["controls"],
                    msg := s!"unsupported release '{inp.release}' (X10 release_gate judges release 'v1')" }

  -- 2. Outside inputs presence and AUTHORITY.toml (C5, C9: always checked, never bypassed)
  let hasEvidence := inp.evidence?.isSome
  if !hasEvidence then
    fs := fs.push (inputMissing "--evidence" "no evidence packet given (pass --evidence DIR)")
  let authRes ← inp.authority
  let authTable? : Option AuthorityTable ← match authRes with
    | .ok t => pure (some t)
    | .error f => fs := fs.push f; pure none

  let evalAtInst? : Option Instant := inp.at?.bind parseRfc3339

  -- 3. Candidate tree SHA-256 (r88 F5, F6: production refuses a tree holding `.v1-inputs` unread, and an unreadable
  --    folder or file of the tree is `input_unreadable:tree` naming it, never an exception)
  let actualTreeSha? ← match ← candidateTreeDigest inp.tree inp.fixtureMode with
    | .ok s => pure (some s)
    | .error f => fs := fs.push f; pure none

  -- 4. Running checker digests (`checker` node, strictly via `IO.appPath` in production; in a fixture, its shims only)
  let (expectedV1Sha?, expectedLinksSha?) ← match facts.v1Digest?, facts.linksDigest? with
    | some v, some l => pure (some v, some l)
    | vOpt, lOpt =>
      if inp.fixtureMode then
        -- r88 F7: each digest the engine did not supply is the fixture's shim; a missing or unreadable shim, or (r95
        -- F7) an empty or malformed one, is an input finding, never replaced by the installed checker's digests.
        let v? : Option String ← match vOpt with
          | some v => pure (some v)
          | none =>
            match ← readCheckerShim inp "checker-v1-sha256.txt" with
            | .ok v => pure (some v)
            | .error f => fs := fs.push f; pure none
        let l? : Option String ← match lOpt with
          | some l => pure (some l)
          | none =>
            match ← readCheckerShim inp "checker-links-sha256.txt" with
            | .ok l => pure (some l)
            | .error f => fs := fs.push f; pure none
        pure (v?, l?)
      else
        match ← computeCheckerDigests with
        | .ok (v, l) => pure (some (vOpt.getD v), some (lOpt.getD l))
        | .error f => fs := fs.push f; pure (none, none)

  -- 5. Read-copy policy, `readCopySha`, pre-read policy pins, and at-act approval (R610.9)
  if inp.policy?.isSome then
    match ← loadReadCopyPolicy inp with
    | .error f => fs := fs.push f
    | .ok rcPolicy =>
      match ← prepareAnonymousReadCopy inp.tree rcPolicy inp.fixtureMode with
      | .error f => fs := fs.push f
      | .ok (_, actualName, rcSha) =>
        if hasEvidence then
          fs := fs ++ (← validateReadCopyPinsAndReads inp rcPolicy rcSha)
          fs := fs ++ (← validateAtActApproval inp rcPolicy actualName)

  -- 6. B-107: Registry projection (`REGISTRY.toml` -> `REGISTRY.tsv`), scope/fold coverage,
  --    independent review from `evidence/process/p05/REVIEWED.tsv`, and call coverage
  let regRowsAndSha? : Option (Array RegistryRow × String) ←
    if inp.policy?.isNone then pure none
    else do
      match ← readPacketFileRaw inp.policy? "--policy" "policy" "REGISTRY.toml" with
      | .error f => fs := fs.push f; pure none
      | .ok (tomlBytes, tomlTxt) =>
        match parseRegistryToml "policy/REGISTRY.toml" tomlTxt with
        | .error f => fs := fs.push f; pure none
        | .ok rows =>
          let tomlSha := sha256Hex tomlBytes
          -- R603.14 (X10 part 4 `scope_differs`; B-107 part 4): the demanded set is read from this registry, so the
          -- registry itself is held to the running checker's pin; a count alone lets one demanded id be swapped
          -- for another at a constant 81.
          -- r88 F7: in a fixture, the fixture's shim only (a missing or unreadable one, or (r95 F7) an empty or
          -- malformed one, is an input finding on its `.v1-inputs` path, never the installed checker's pin); in
          -- production, the installed checker's. The form check below is for the engine's pin and the installed one.
          let pin? : Option String ← match facts.registryPin? with
            | some p => pure (some (trimStr p))
            | none =>
              if inp.fixtureMode then
                match ← readCheckerShim inp "checker-registry-sha256.txt" with
                | .ok p => pure (some p)
                | .error f => fs := fs.push f; pure none
              else
                match ← checkerRegistryPin with
                | .ok p => pure (some p)
                | .error f => fs := fs.push f; pure none
          if let some pin := pin? then
            if !isHexLower64 pin then
              fs := fs.push (inputMalformed "checker/chain/REGISTRY.sha256"
                s!"the registry pin '{pin}' is not 64 lower-case hex digits")
            else if pin != tomlSha then
              fs := fs.push {
                key := mkKey "scope_differs" ["controls"]
                msg := s!"policy/REGISTRY.toml ({tomlSha}) is not the registry the running checker pins ({pin}): its demanded set is not the ruled one (R603.14, R647.1), whatever its count"
              }
          match ← readPolicy inp "REGISTRY.tsv" with
          | .error f => fs := fs.push f
          | .ok tsvTxt =>
            let expectedTsv := emitRegistryTsv rows
            if tsvTxt != expectedTsv then
              fs := fs.push {
                key := mkKey "registry_tsv_drift" ["policy/REGISTRY.tsv"]
                msg := "policy/REGISTRY.tsv differs from canonical projection of policy/REGISTRY.toml"
              }
          pure (some (rows, tomlSha))

  let reviewedRows? : Option (Array ReviewRow) ←
    if !hasEvidence then pure none
    else do
      match ← readEvidence inp "process/p05/REVIEWED.tsv" with
      | .error f => fs := fs.push f; pure none
      | .ok txt =>
        match parseReviewedTsv "evidence/process/p05/REVIEWED.tsv" txt with
        | .ok rs => pure (some rs)
        | .error f => fs := fs.push f; pure none

  let rawControlsRep? : Option ControlsReport ← match facts.controlsReport? with
    | some cr => pure (some cr)
    | none =>
      match ← readFixtureShimText? inp "controls-report.toml" with
      | .ok (some txt) =>
        match parseFixtureControlsReport ".v1-inputs/controls-report.toml" txt with
        | .ok cr => pure (some cr)
        | .error f => fs := fs.push f; pure none
      | .error f => fs := fs.push f; pure none
      | .ok none =>
        fs := fs.push {
          key := mkKey "report_absent" ["controls"]
          msg := "controls report absent (verifyControls did not supply a completed ControlsReport; only a release run proves the controls: v1 chain --release v1, v1 tag)"
        }
        pure none

  let mut canonicalControlsSha? : Option String := none
  if let some cr := rawControlsRep? then
    -- gofaster8 ctlreport: a report proves the controls of one checker build. One whose `v1_sha256` or `links_sha256`
    -- is not the running checker's (step 4: the engine's, else `IO.appPath`'s; a fixture's shim in a fixture) was made
    -- by another checker tree or revision: it is not this run's report.
    let otherV1 := expectedV1Sha?.any (· != cr.v1Sha256)
    let otherLinks := expectedLinksSha?.any (· != cr.linksSha256)
    if otherV1 || otherLinks then
      fs := fs.push {
        key := mkKey "other_cut" ["controls"]
        msg := s!"controls report is of another checker: v1_sha256 '{cr.v1Sha256}', links_sha256 '{cr.linksSha256}'; the running checker's are '{expectedV1Sha?.getD ""}', '{expectedLinksSha?.getD ""}'"
      }
    if let some (rows, regSha) := regRowsAndSha? then
      if cr.registrySha256 != regSha then
        fs := fs.push {
          key := mkKey "registry_digest_mismatch" ["policy/REGISTRY.toml"]
          msg := s!"controls report registry_sha256 '{cr.registrySha256}' != policy/REGISTRY.toml '{regSha}'"
        }
      fs := fs ++ registryCoverage rows cr.entries #[] false facts.expectedDemandedCount?
        (V1.Release.deferredCheckNames V1.Release.conditions)
      fs := fs ++ carryMarkFindings rows cr.entries
    -- carry-x23 settle: the forward direction only (an after-tag entry must be validly listed: the fail-open side). The
    -- reverse (a listed control held at v1/all) is fail-safe, since that control is judged in full, and holds by
    -- construction in a release run (the report is the running checker's: other_cut); checked here it refused every
    -- report not made from this checker's own list (fixes/n1-03-test.lean, n1-02, x10-r88, relprep: toy reports).
    fs := fs ++ carryListFindings V1.Carry.entries cr.entries false
    if let some revRows := reviewedRows? then
      fs := fs ++ reviewFindings cr.entries revRows
    -- A control the controls proof left UNRUN (a timeout in one of its fixtures or probes) is not absent (INTERFACE
    -- part 3): it is a timeout of this core, and the report is not complete, so no digest of it is bound below.
    let unrun := cr.entries.filter (fun e => releaseRuns e.release && e.status == "UNRUN")
    if let some e0 := unrun[0]? then
      tos := tos.push {
        step := "controls"
        msg := s!"{unrun.size} control(s) UNRUN in this run's controls proof, the first {e0.id}: {e0.reason}"
      }
    for e in cr.entries do
      if releaseRuns e.release && e.status != "PRESENT" && e.status != "UNRUN" then
        fs := fs.push {
          key := mkKey "absent" [anchorForControl e.id]
          msg := s!"control {e.id} ({e.release}) is {e.status}: {e.reason}"
        }
    match finalizeCallCoverage cr facts.callLog? with
    | .error f => fs := fs.push f
    | .ok (finalRep, callFs) =>
      fs := fs ++ callFs
      if unrun.isEmpty then
        canonicalControlsSha? := some (canonicalControlsSha256 finalRep)

  -- 7. Upstream chain state (`chainSoFar?` or fixture shim in fixture mode only)
  let chainState? : Option (Array NodeOutcome × Array EdgeOutcome) ← match facts.nodes?, facts.edges? with
    | some ns, some es => pure (some (ns, es))
    | _, _ =>
      match ← readFixtureShimText? inp "chain-state.toml" with
      | .ok (some txt) =>
        match parseFixtureChainState ".v1-inputs/chain-state.toml" txt with
        | .ok st => pure (some st)
        | .error f => fs := fs.push f; pure none
      | .error f => fs := fs.push f; pure none
      | .ok none =>
        fs := fs.push {
          key := mkKey "report_absent" ["chain"]
          msg := "chain report absent (evaluateGraph did not supply upstream chain state)"
        }
        pure none

  if let some (nodes, edges) := chainState? then
    -- BUILD-RULES 1-2 (no vacuous pass): an empty or partial chain report is not a green chain. The report must hold
    -- an outcome for each graph node this edge reads (`book:I`, `wholebook:I`); one without them is absent.
    let unseen := #["book:I", "wholebook:I"].filter (fun nd => !(nodes.any (·.node == nd)))
    if !unseen.isEmpty then
      fs := fs.push {
        key := mkKey "report_absent" ["chain"]
        msg := s!"chain report holds no outcome for {String.intercalate ", " unseen.toList} ({nodes.size} nodes, {edges.size} edges): an empty or partial report is not a green chain"
      }
    -- A node left unchecked by a timeout (`isTimeout`; `evaluateGraph` keeps red precedence, so a red node never is
    -- one) is a timeout of this core, never `red:<node>` (INTERFACE part 3).
    let unchecked := nodes.filter (fun n => n.node != "release:v1" && !n.isGreen && n.isTimeout)
    if let some n0 := unchecked[0]? then
      tos := tos.push {
        step := "upstream"
        msg := s!"{unchecked.size} upstream node(s) unchecked: timeout, the first {n0.node}: {if n0.cause.isEmpty then "timeout" else n0.cause}"
      }
    for n in nodes do
      if n.node != "release:v1" && !n.isGreen && !n.isTimeout then
        fs := fs.push {
          key := mkKey "red" [safeNodeAnchor n.node]
          msg := s!"upstream node {n.node} is red: {if n.cause.isEmpty then "failed" else n.cause}"
        }
    for e in edges do
      if e.status == "missing" then
        fs := fs.push {
          key := mkKey "missing_edge" [safeEdgeAnchor e.id]
          msg := s!"edge '{e.id}' ({e.toNode}) is missing"
        }

  -- 8. Complete source inventory (excludes ONLY DECISION.toml, OWNER-WORD.toml and the act set; includes PRIVATE-RUN.toml)
  let actualInv? : Option (Array (String × String)) ←
    if !hasEvidence || inp.policy?.isNone then pure none
    else match ← collectSourceInventory inp with
      | .ok inv => pure (some inv)
      | .error invErrs => fs := fs ++ invErrs; pure none

  -- A chain with an unchecked node has no complete outcome to bind: its timeout (step 7) keeps the gate from passing,
  -- and the payload's `chain_sha256` is not compared with it (a timeout is never a `decision_binding` finding).
  let canonicalChainSha? : Option String :=
    match chainState?, actualInv? with
    | some (ns, es), some inv =>
      if ns.any (fun n => n.node != "release:v1" && !n.isGreen && n.isTimeout) then none
      else some (canonicalChainSha256 ns es inv)
    | _, _ => none

  -- 9. Cut MANIFEST.tsv and `evidence/release/PRIVATE-RUN.toml`
  let manifestSha? : Option String ← do
    let mp := inp.tree / "MANIFEST.tsv"
    if !(← isRegularFile mp) then
      fs := fs.push (inputMissing "MANIFEST.tsv" "missing cut MANIFEST.tsv")
      pure none
    else
      let mb ← try IO.FS.readBinFile mp catch e =>
        fs := fs.push (inputUnreadable "MANIFEST.tsv" s!"cannot read MANIFEST.tsv: {e}")
        pure ByteArray.empty
      if mb.isEmpty then
        fs := fs.push (inputEmpty "MANIFEST.tsv" "empty cut MANIFEST.tsv")
        pure none
      else pure (some (sha256Hex mb))

  if hasEvidence then
    match ← readEvidence inp "release/PRIVATE-RUN.toml" with
    | .error f => fs := fs.push f
    | .ok prTxt =>
      match parsePrivateRunToml "evidence/release/PRIVATE-RUN.toml" prTxt with
      | .error f => fs := fs.push f
      | .ok pr =>
        if pr.phase != "private-preparation" || pr.releaseAuthorized then
          fs := fs.push {
            key := mkKey "red" ["private_run"]
            msg := "PRIVATE-RUN.toml must be from non-authorizing private-preparation phase (release_authorized = false)"
          }
        if pr.evaluator != "v1" then
          fs := fs.push {
            key := mkKey "other_cut" ["private_run"]
            msg := s!"PRIVATE-RUN.toml evaluator is '{pr.evaluator}', expected 'v1'"
          }
        if let some vSha := expectedV1Sha? then
          if pr.v1Sha256 != vSha then
            fs := fs.push {
              key := mkKey "other_cut" ["private_run"]
              msg := s!"PRIVATE-RUN.toml v1_sha256 '{pr.v1Sha256}' != running checker '{vSha}'"
            }
        if let some lSha := expectedLinksSha? then
          if pr.linksSha256 != lSha then
            fs := fs.push {
              key := mkKey "other_cut" ["private_run"]
              msg := s!"PRIVATE-RUN.toml links_sha256 '{pr.linksSha256}' != running map '{lSha}'"
            }
        if let some mSha := manifestSha? then
          if pr.cutManifestSha256 != mSha then
            fs := fs.push {
              key := mkKey "other_cut" ["private_run"]
              msg := s!"PRIVATE-RUN.toml cut_manifest_sha256 '{pr.cutManifestSha256}' != cut MANIFEST.tsv '{mSha}'"
            }
        if pr.inputs.any (fun (p, _) => p == "evidence/release/PRIVATE-RUN.toml" || p.endsWith "/PRIVATE-RUN.toml") then
          fs := fs.push {
            key := mkKey "red" ["private_run"]
            msg := "PRIVATE-RUN.toml feeds itself into its own inputs"
          }
        -- X10 part 4 (`private_run` incomplete) and part 6: the required private coverage "comes from the pinned map
        -- and release scope, not a list chosen by the receipt", nor a short list in code. With the engine's chain
        -- report (`facts.edges?`): every concrete edge of this run, by id, target and check (each unit's edge is a
        -- result of its own; r88 F4b: a result naming the edge and target but another check covers nothing), that is
        -- not missing and does not target `release:v1` (the gate and every other edge into the release node, which this
        -- public run judges itself). Ids alone only where a caller names them (`requiredPrivateEdges?`); a fixture
        -- without engine facts keeps the one-edge default its shims were written for (a fixture is never a release
        -- decision: `v1 tag` has no fixture mode).
        let reqPrivEdges : Array (String × String × String) := match facts.requiredPrivateEdges?, facts.edges? with
          | some xs, _ => xs.map (fun x => (x, "", ""))
          | none, some es =>
            (es.filter (fun e => e.toNode != "release:v1" && e.status != "missing")).map
              (fun e => (e.id, e.toNode, e.check))
          | none, none => if inp.fixtureMode then #[("book_complete", "", "")] else #[]
        if reqPrivEdges.isEmpty then
          fs := fs.push {
            key := mkKey "red" ["private_run"]
            msg := "no required private prerequisite is known (no chain report from the engine): the receipt cannot be judged complete"
          }
        let omitted := reqPrivEdges.filter (fun (reqId, reqTo, reqCheck) =>
          !(pr.results.any (fun r => r.id == reqId && (reqTo.isEmpty || r.toNode == reqTo) &&
            (reqCheck.isEmpty || r.check == reqCheck))))
        if let some (oId, oTo, oCheck) := omitted[0]? then
          fs := fs.push {
            key := mkKey "red" ["private_run"]
            msg := s!"PRIVATE-RUN.toml omits {omitted.size} required private prerequisite result(s), the first '{oId}'{if oTo.isEmpty then "" else " at " ++ oTo}{if oCheck.isEmpty then "" else " by check '" ++ oCheck ++ "'"}"
          }
        for r in pr.results do
          if r.status != "pass" && !V1.Release.deferralExempts facts.deferredEdgeIds r.id r.check r.toNode r.status then
            fs := fs.push {
              key := mkKey "red" ["private_run"]
              msg := s!"PRIVATE-RUN.toml prerequisite '{r.id}' ({r.toNode}) has status '{r.status}'"
            }

  -- 10. Immutable rehearsal decision payload (`evidence/release/DECISION.toml`)
  let decision? : Option DecisionPayload ←
    if !hasEvidence then pure none
    else match ← readPacketFileRaw inp.evidence? "--evidence" "evidence" "release/DECISION.toml" with
      | .error f => fs := fs.push f; pure none
      | .ok (dBytes, dTxt) =>
        match parseDecisionToml "evidence/release/DECISION.toml" dTxt dBytes with
        | .error f => fs := fs.push f; pure none
        | .ok dec =>
          if dec.evaluator != "v1" then
            fs := fs.push {
              key := mkKey "non_v1_evaluator" ["decision"]
              msg := s!"DECISION.toml evaluator is '{dec.evaluator}', expected 'v1'"
            }
          else if let some vSha := expectedV1Sha? then
            if dec.v1Sha256 != vSha then
              fs := fs.push {
                key := mkKey "non_v1_evaluator" ["decision"]
                msg := s!"DECISION.toml v1_sha256 '{dec.v1Sha256}' != running build '{vSha}'"
              }
          if let some tSha := actualTreeSha? then
            if dec.treeSha256 != tSha then
              fs := fs.push {
                key := mkKey "other_target" ["decision"]
                msg := s!"DECISION.toml tree_sha256 '{dec.treeSha256}' != candidate tree '{tSha}'"
              }
          if let some cSha := canonicalControlsSha? then
            if dec.controlsSha256 != cSha then
              fs := fs.push {
                key := mkKey "decision_binding" ["controls"]
                msg := s!"DECISION.toml controls_sha256 '{dec.controlsSha256}' != canonical controls digest '{cSha}'"
              }
          if let some chSha := canonicalChainSha? then
            if dec.chainSha256 != chSha then
              fs := fs.push {
                key := mkKey "decision_binding" ["chain"]
                msg := s!"DECISION.toml chain_sha256 '{dec.chainSha256}' != canonical chain digest '{chSha}'"
              }
          -- Excluded entries are invalid even when another packet input cannot be inventoried.
          for (p, _) in dec.inputs do
            if authorizationExcludedPaths.contains p then
              fs := fs.push {
                key := mkKey "decision_inputs" [safePathAnchor p]
                msg := s!"DECISION.toml source inventory must exclude authorization or act-time artifact '{p}'"
              }
          if let some actInv := actualInv? then
            let mut actMap : Std.HashMap String String := {}
            for (p, h) in actInv do actMap := actMap.insert p h
            let mut decMap : Std.HashMap String String := {}
            for (p, h) in dec.inputs do
              decMap := decMap.insert p h
              if authorizationExcludedPaths.contains p then continue
              match actMap[p]? with
                | none =>
                  fs := fs.push {
                    key := mkKey "decision_inputs" [safePathAnchor p]
                    msg := s!"DECISION.toml source inventory lists removed/extra input '{p}'"
                  }
                | some ah =>
                  if ah != h then
                    fs := fs.push {
                      key := mkKey "stale" ["decision", safePathAnchor p]
                      msg := s!"source input '{p}' changed since DECISION.toml ({h} -> {ah})"
                    }
            for (p, _) in actInv do
              if !decMap.contains p then
                fs := fs.push {
                  key := mkKey "decision_inputs" [safePathAnchor p]
                  msg := s!"DECISION.toml source inventory omits current source input '{p}'"
                }
          pure (some dec)

  -- 11. Owner's word (`evidence/release/OWNER-WORD.toml`)
  if hasEvidence then
    match ← readEvidence inp "release/OWNER-WORD.toml" with
    | .error f => fs := fs.push f
    | .ok owTxt =>
      match parseOwnerWordToml "evidence/release/OWNER-WORD.toml" owTxt with
      | .error f => fs := fs.push f
      | .ok ow =>
        if isPendingWord ow.tag ow.owner ow.words then
          fs := fs.push {
            key := mkKey "pending" ["owner_word"]
            msg := "evidence/release/OWNER-WORD.toml still contains PENDING or TODO"
          }
        if isPlaceholderOrDryRun ow.tag ow.ruling ow.owner ow.words then
          fs := fs.push {
            key := mkKey "placeholder" ["owner_word"]
            msg := s!"evidence/release/OWNER-WORD.toml is a dry-run/placeholder word (ruling='{ow.ruling}', tag='{ow.tag}')"
          }
        if let some atbl := authTable? then
          let granted := atbl.grants "release:v1"
          if !granted.contains ow.ruling then
            fs := fs.push {
              key := mkKey "ungranted" ["owner_word"]
              msg := s!"owner word ruling '{ow.ruling}' does not hold an in-force, unretired grant for 'release:v1' at --at"
            }
        if let some tSha := actualTreeSha? then
          if ow.treeSha256 != tSha then
            fs := fs.push {
              key := mkKey "tree_mismatch" ["owner_word"]
              msg := s!"owner word tree_sha256 '{ow.treeSha256}' != candidate tree '{tSha}'"
            }
        if let some cSha := canonicalControlsSha? then
          if ow.controlsSha256 != cSha then
            fs := fs.push {
              key := mkKey "controls_mismatch" ["owner_word"]
              msg := s!"owner word controls_sha256 '{ow.controlsSha256}' != canonical controls digest '{cSha}'"
            }
        if let some dec := decision? then
          if ow.decisionSha256 != dec.rawBytesSha then
            fs := fs.push {
              key := mkKey "decision_word_mismatch" ["decision"]
              msg := s!"owner word decision_sha256 '{ow.decisionSha256}' != DECISION.toml bytes '{dec.rawBytesSha}'"
            }
          if !dec.controlsProvedAtInst.le ow.givenAtInst then
            fs := fs.push {
              key := mkKey "after_acceptance" ["controls"]
              msg := s!"controls_proved_at '{dec.controlsProvedAt}' is after owner word given_at '{ow.givenAt}'"
            }
        if let some nowInst := evalAtInst? then
          if !ow.givenAtInst.le nowInst then
            fs := fs.push {
              key := mkKey "decision_time" ["decision"]
              msg := s!"evaluation time --at is earlier than owner word given_at '{ow.givenAt}'"
            }

  return { findings := fs, timeouts := tos }

/-- Tier-file entry point registered for `release_gate` (uses engine facts when available via `releaseGateCoreWith`,
    or fixture shims strictly in fixture mode; fails closed in production when engine facts are absent). -/
def releaseGateCore (inp : CoreIn) : IO CoreOut :=
  releaseGateCoreWith inp {}

/-! ### 10. Control metadata (`X10`, with `B-107` folded) -/

def control : Control := {
  id := "X10"
  family := "edition"
  scope := "release"
  control := "The release node: every node above green; controls proved present, reviewed and called (B-107); the owner's word"
  redWhen := "any upstream node red, any control absent/unreviewed/uncalled/drifted, or owner word/decision/private-run/read-copy invalid"
  upstream := "all"
  release := "v1"
  note := "Owns book_complete (290) and release_gate (300); folds B-107 (registry projection, registry-pinned scope (R603.14, R647.1), fold binding, P05 review gate, call coverage); enforces R610.9 readCopySha/policy pins, private preparation, immutable decision payload, and granted owner word"
  folds := #["B-107"]
  edges := #[
    {
      id := "book_complete"
      -- I0 join (MERGE-RULES M4; ADAPT B-91 item 5): B-91's `lint` node joins book_complete's `from`.
      -- I0 join (WAVE-RULES 5, made once): `clear:u` (W01, W02, W03, W04).
      -- bz begin
      fromPats := #["index", "certificate", "graph", "companions", "axioms-doc", "figures:u", "lint", "clear:u", "bookzero-audit"]
      -- bz end
      toPat := "book:I"
      check := "book_complete"
      status := .built
      order := 290
      note := "All Book I proposition files, index, front matter, and artifacts exist and aggregate cleanly"
    },
    {
      id := "release_gate"
      -- I0 join (WAVE-RULES 5, made once): `wholebook:I` (W01, W02, W04); `findings:I` (W03, review fix 02);
      -- `process-ok` (W08, W11, W12); `cut:I` (W10a). (I1 step 34: on N1's widened `from`, n1rev/review/PORT.md 1a.)
      fromPats := #["book:I", "wholebook:I", "evidence", "release-inputs", "process", "policy", "checker", "evaluation", "findings:I", "process-ok", "cut:I"]
      toPat := "release:v1"
      check := "release_gate"
      status := .built
      order := 300
      note := "Release gate (X10 + B-107): release:v1 is green only when every upstream node is green, every demanded control of the pinned registry is proved/reviewed/called, read-copy pins hold, private preparation matches this cut, and a granted owner word binds the immutable decision payload and candidate tree"
    }
  ]
  routes := #[
    {
      check := "book_complete"
      clean := "testdata/chain/X10/clean"
      plant := "testdata/chain/X10/plant-book-complete"
      target := "book:I"
      key := "missing:AXIOMS.md"
      keyPrefix := "missing:"
    },
    {
      check := "release_gate"
      clean := "testdata/chain/X10/clean"
      plant := "testdata/chain/X10/plant-owner-word-tree-mismatch"
      target := "release:v1"
      key := "tree_mismatch:owner_word"
      keyPrefix := "tree_mismatch:"
    }
  ]
  plants := #[
    { check := "release_gate", fixture := "testdata/chain/X10/plant-control-absent",
      target := "release:v1", key := "absent:E13" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-tree-substituted",
      target := "release:v1", key := "other_target:decision" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-controls-after-acceptance",
      target := "release:v1", key := "after_acceptance:controls" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-owner-word-placeholder",
      target := "release:v1", key := "placeholder:owner_word" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-owner-word-ungranted",
      target := "release:v1", key := "ungranted:owner_word" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-authority-schema",
      target := "release:v1", key := "input_malformed:policy/AUTHORITY.toml" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-missing-at",
      target := "release:v1", key := "input_missing:--at" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-missing-evidence",
      target := "release:v1", key := "input_missing:--evidence" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-missing-policy",
      target := "release:v1", key := "input_missing:--policy" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-missing-decision",
      target := "release:v1", key := "input_missing:evidence/release/DECISION.toml" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-missing-read-copy-policy",
      target := "release:v1", key := "input_missing:policy/READ-COPY.toml" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-read-copy-policy-changed",
      target := "release:v1", key := "read_copy_policy_changed:evidence/reads/book/LAUNCH.tsv" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-read-copy-undefined",
      target := "release:v1", key := "read_copy_undefined:evidence/signoff/APPROVAL.toml" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-read-copy-named",
      target := "release:v1", key := "red:wholebook:I" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-decision-word-mismatch",
      target := "release:v1", key := "decision_word_mismatch:decision" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-decision-stale",
      target := "release:v1", key := "stale:decision:policy/AUTHORITY.toml" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-private-run-other-cut",
      target := "release:v1", key := "other_cut:private_run" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-non-v1-evaluator",
      target := "release:v1", key := "non_v1_evaluator:decision" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-controls-incomplete",
      target := "release:v1", key := "controls_incomplete:controls" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-registry-tsv-drift",
      target := "release:v1", key := "registry_tsv_drift:policy/REGISTRY.tsv" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-registry-unregistered",
      target := "release:v1", key := "unregistered:A-98" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-registry-fold-unbound",
      target := "release:v1", key := "fold_unbound:A-99" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-registry-unreviewed",
      target := "release:v1", key := "unreviewed:E01" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-registry-selfreview",
      target := "release:v1", key := "review_not_independent:E14" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-registry-never-called",
      target := "release:v1", key := "never_called:E14" },
    { check := "release_gate", fixture := "testdata/chain/X10/plant-registry-demanded-deferred",
      target := "release:v1", key := "disposition:P02" }
  ]
  inputs := #[
    "MANIFEST.tsv",
    "--evidence:release/",
    "--evidence:reads/",
    "--evidence:process/",
    "--evidence:signoff/",
    "--policy:AUTHORITY.toml",
    "--policy:READ-COPY.toml",
    "--policy:REGISTRY.toml",
    "--policy:REGISTRY.tsv",
    "checker:chain/REGISTRY.sha256",
    "--at",
    "--release",
    "whole candidate tree bytes (R013.2; RELEASE-NOTES.md sign-off span via READ-COPY.toml)",
    "book_complete required files (book/I/index.md, book/I/front.md, CERTIFICATE.md, GRAPH.md, AXIOMS.md, unit files)"
  ]
  causes := #[
    "no_units", "missing", "invalid_gate",
    "red", "missing_edge", "report_absent", "absent", "scope_differs", "after_acceptance", "incomplete",
    "pending", "placeholder", "ungranted", "read_copy_undefined", "read_copy_policy_changed",
    "tree_mismatch", "controls_mismatch", "controls_incomplete",
    "decision_word_mismatch", "decision_inputs", "decision_time", "decision_binding",
    "other_target", "non_v1_evaluator", "stale", "other_cut",
    "registry_tsv_drift", "registry_digest_mismatch", "unregistered", "fold_unbound", "disposition",
    "unresolved", "fixture_absent", "clean_red", "plant_green", "plant_wrong_key",
    "unwired", "never_called", "unreviewed", "review_not_independent", "review_not_passed"
  ]
  legacyCauses := #[]
  cores := #[
    ("book_complete", .global bookCompleteCore),
    ("release_gate", .global releaseGateCore)
  ]
}

end V1.Controls.X10

/-! ## Adapter -/

namespace V1.Controls.X10

open V1.Chain

/-- Bridge a `ChainReport` into `ReleaseFacts` for callers (`V1/Tag.lean` and the future round-10
    `evaluateGraph` last-edge hook). An edge's status is `fail` only for a plain failure of an edge that is not missing:
    a fail holding a `timeout:` finding is `timeout`, a missing edge's plain failure is `missing`, and an edge with no
    result (not missing from the map) is `not evaluated`. -/
def ReleaseFacts.ofChainReport (rep : ChainReport)
    (controlsReport? : Option ControlsReport := none)
    (callLog? : Option (Array (String × String)) := none)
    (v1Digest? : Option String := none)
    (linksDigest? : Option String := none)
    (expectedDemandedCount? : Option Nat := none)
    (requiredPrivateEdges? : Option (Array String) := none) : ReleaseFacts :=
  let nodes := rep.nodes.map fun ns =>
    { node := ns.node, isGreen := ns.isGreen, isTimeout := ns.isTimeout, cause := ns.cause?.getD "" }
  let edges := rep.edges.map fun e =>
    let st := match rep.edgeResults[e.key]? with
      | some .pass => "pass"
      | some (.fail fs) =>
        if (EdgeResult.fail fs).timeoutStep?.isSome then "timeout"
        else if e.status == .missing then "missing" else "fail"
      | some .missing => "missing"
      | some (.timeout _ _) => "timeout"
      | none => if e.status == .missing then "missing" else "not evaluated"
    { id := e.id, check := e.check, toNode := e.toNode, status := st }
  {
    nodes? := some nodes
    edges? := some edges
    controlsReport?
    callLog?
    v1Digest?
    linksDigest?
    expectedDemandedCount?
    requiredPrivateEdges?
  }

end V1.Controls.X10

/-! ## E1's adapter names, for their callers on F1 (I1 step 34; n1rev/review/PORT.md 1b) -/

namespace V1.Controls.X10

open V1.Chain V1.Controls

/-- E1's facts copier name; `fixes/03-test.lean:17` (Astra's E1 test) lists it and must find it. -/
structure ReleaseGateFacts where
  edgeId : String
  toNode : String

def releaseGateFacts (_ctx : ChainCtx) (e : ConcreteEdge) : ReleaseGateFacts := { edgeId := e.id, toNode := e.toNode }

/-- `All.leanChecks` names `X10.checks`. Empty: `release_gate` is tier file, registered by `cores` (binding it here too
    would bind it twice: `controls.check_names_bound_once`). -/
def checks : Array (String × EdgeCheckFn) := #[]

end V1.Controls.X10

namespace V1.Chain

def checkBookComplete : EdgeCheckFn :=
  V1.Controls.fileCoreAdapter (.global V1.Controls.X10.bookCompleteCore)

/-- E1's guard, then N1's gate. F1's Tests.lean wants exactly `invalid_gate:foundations_lock` here. -/
def checkReleaseGate : EdgeCheckFn := fun ctx e => do
  if e.id != "release_gate" || e.toNode != "release:v1" then
    return .fail #[{
      key := s!"invalid_gate:{e.id}"
      msg := s!"release_gate check is only valid on edge 'release_gate' targeting 'release:v1' (got id='{e.id}', to='{e.toNode}')" }]
  V1.Controls.fileCoreAdapter (.global V1.Controls.X10.releaseGateCore) ctx e

end V1.Chain
