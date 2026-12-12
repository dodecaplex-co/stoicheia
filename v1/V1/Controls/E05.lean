import V1.Common
import V1.Agree
import V1.Controls.Core
import V1.Controls.Adapt
-- C1 (I1 re-cut, gofaster5 F1): Checks.lean's two C1 imports for E05, moved with its body
import V1.Chain.Departures
import V1.Chain.CitationPolicy

/-!
# E05: citations by sentence: under each Euclid sentence the Lean cites what Heath's brackets cite

Tier `lean` (unit). Adapted from FIX6C `V1/Chain/Checks.lean` (`evalProofCitations`,
`checkProofCitations` and their E05-only helpers). C1 (I0 step 06, re-cut here at E1's landing by I1): implicit
straight production, the I.5 isosceles setting-out, back references, the empty-sentence input finding, sentence keys
anchored by `citationSentenceAnchor`, and the record's listed departures (`evalListedFindings`, which the route uses).
S5 (reviews F1, F2, F3, F5, F6): code before the first sentence is judged (`extra`), `readInput`/`readRecord` guard
both declared inputs (`Elements/BookI/PropNN.lean` and `review/I/NN.toml`) fail closed against symlinks, FIFOs and
empty/malformed records with `input_*` causes, `splitTimeouts` carries timeouts beside findings, and `redWhen` and the
note say the departure exception and the listing's own reds.
-/

namespace V1.Controls.E05

open V1.Chain
open V1.Controls

/-! ## Core -/

/-- Resolve the supplied root, then refuse links and special files below it before reading
    (S5 cross-cutting input guard: missing -> `input_missing`, symlink/FIFO/non-regular/non-UTF-8 ->
    `input_unreadable`, zero-byte -> `input_empty`). -/
private def readInput (inp : CoreIn) (rel : String) : IO (Except Finding String) := do
  try
    let mut p ← IO.FS.realPath inp.tree
    let parts := (rel.splitOn "/").toArray
    for i in [:parts.size] do
      p := p / parts[i]!
      let m ← try p.symlinkMetadata catch e =>
        if (match e with | .noFileOrDirectory .. => true | _ => false) then
          return .error (inputMissing rel s!"missing {rel}")
        return .error (inputUnreadable rel s!"{rel}: cannot inspect path")
      if m.type == .symlink || (i + 1 < parts.size && m.type != .dir) ||
          (i + 1 == parts.size && m.type != .file) then
        return .error (inputUnreadable rel s!"{rel}: symlink or nonregular input")
    match ← readUtf8File p with
    | .error e => return .error (inputUnreadable rel s!"{rel}: {e}")
    | .ok txt =>
      if txt.isEmpty then return .error (inputEmpty rel s!"{rel}: empty input")
      return .ok txt
  catch e =>
    if (match e with | .noFileOrDirectory .. => true | _ => false) then
      return .error (inputMissing rel s!"missing {rel}")
    return .error (inputUnreadable rel s!"{rel}: cannot inspect root")

/-- S5 timeout separation (BUILD-RULES 6): carry `timeout:<step>` entries in `CoreOut.timeouts`
    beside independent findings, never inside `findings`. -/
private def splitTimeouts (fs : Array Finding) : CoreOut :=
  let isTimeout := fun (f : Finding) => f.key.startsWith "timeout:"
  {
    findings := fs.filter (!isTimeout ·)
    timeouts := (CoreOut.ofLegacy (fs.filter isTimeout)).timeouts
  }

/-- S5 review E05 F2, F3: read `review/I/NN.toml` fail closed with `input_*` causes before C1 applies departures.
    Blanks or comments alone -> `input_empty`; invalid TOML or non-table `route` -> `input_malformed`.
    When `requireRoute` is true (`E05.core`), an absent `[route]` table is also `input_malformed`; `evalListedFindings`
    passes `false` so E07 can still emit `route_kind` when `[route]` is absent. -/
private def readRecord (inp : CoreIn) (rel : String) (requireRoute : Bool := true) : IO (Except Finding Base.Value) := do
  let txt ← match ← readInput inp rel with
    | .error err => return .error err
    | .ok s => pure s
  if (trimStr txt).isEmpty then
    return .error (inputEmpty rel s!"{rel}: empty review record")
  let doc ← match parseTomlStr txt with
    | .error e => return .error (inputMalformed rel s!"{rel}: {e}")
    | .ok d => pure d
  if (valDict? doc).all (·.isEmpty) then
    return .error (inputEmpty rel s!"{rel}: no table or key, comments alone")
  match valField? doc "route" with
  | some r =>
    if (valDict? r).isNone then
      return .error (inputMalformed rel s!"{rel}: route must be a table")
  | none =>
    if requireRoute then
      return .error (inputMalformed rel s!"{rel}: review requires a route table")
  return .ok doc

structure Facts where
  timedOutMods : Std.HashSet String
  failedBuildMods : Std.HashMap String String
  builtModules : Array String
  envAuditTimedOut : Bool
  envAuditErr? : Option String
  propMetaMap : Std.HashMap Nat PropDeclMeta
  propElabMap : Std.HashMap Nat PropElabInfo

private def linesPostulate1Calls (elabInfo : PropElabInfo) (lineNums : Array Nat) : Array Postulate1Call := Id.run do
  let mut lineSet : Std.HashSet Nat := {}
  for ln in lineNums do lineSet := lineSet.insert ln
  let mut out : Array Postulate1Call := #[]
  for call in elabInfo.postulate1Calls do
    if lineSet.contains call.line then
      out := out.push call
  return out

private def matchPrefixNat (seg pre : String) : Option Nat :=
  if seg.startsWith pre then
    let rest := String.ofList (seg.toList.drop pre.length)
    if !rest.isEmpty && rest.toList.all Char.isDigit then rest.toNat? else none
  else none

private def parseHeathCiteItem (rawPiece : String) : Option String :=
  let s := (trimStr rawPiece).replace " " ""
  if let some k := matchPrefixNat s "I." then some s!"Prop{k}"
  else if let some k := matchPrefixNat s "Post." then some s!"Postulate{k}"
  else if let some k := matchPrefixNat s "C.N." then some s!"CommonNotion{k}"
  else if let some k := matchPrefixNat s "Def." then
    if k == 10 then some "IsRightAngle"
    else if k == 23 then some "Parallel"
    else some s!"Definition{k}"
  else none

private def extractHeathBracketCites (rawDashLines : Array String) : Array String := Id.run do
  let joined := wsCollapse (" ".intercalate rawDashLines.toList)
  let cs := joined.toList.toArray
  let mut out : Array String := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '[' then
      let mut j := i + 1
      while j < cs.size && cs[j]! != ']' do j := j + 1
      if j < cs.size then
        let inside := String.ofList (cs.extract (i + 1) j).toList
        for p1 in inside.splitOn ";" do
          for p2 in p1.splitOn "," do
            for p3 in p2.splitOn " and " do
              if let some c := parseHeathCiteItem p3 then
                if !out.contains c then out := out.push c
        i := j + 1
        continue
    i := i + 1
  return out

/-- The citations a sentence asks for by its instruction alone: `(required, allowed beneath)`. Public for its test
    (I1 step 39, no behaviour change; `fixes/40-test.lean`). -/
def extractImplicitEuclidCites (rawDashLines : Array String) : Array String × Array String := Id.run do
  let low := (wsCollapse (" ".intercalate rawDashLines.toList)).toLower
  let mut req : Array String := #[]
  let mut opt : Array String := #[]
  let pushUniq := fun (a : Array String) (x : String) => if a.contains x then a else a.push x

  let isJoin := containsSub low "be joined" ||
    (containsSub low "be drawn" && containsSub low "let " &&
      !(containsSub low "parallel" || containsSub low "at right angles" ||
        containsSub low "circle" || containsSub low "perpendicular" ||
        containsSub low "drawn through"))
  if isJoin then
    req := pushUniq req "Postulate1"

  let isDrawnThrough := containsSub low "drawn through to " || (containsSub low "drawn through" && !containsSub low "parallel")
  let isProduce :=
    (containsSub low "be produced" || containsSub low "joined and produced") &&
    !containsSub low "one side of it" &&
    !containsSub low "when produced" &&
    !containsSub low "produced indefinitely"
  if isDrawnThrough || isProduce || implicitStraightProduction (" ".intercalate rawDashLines.toList) then
    req := pushUniq req "Postulate2"
    if isDrawnThrough then
      opt := pushUniq opt "Postulate1"

  -- GATE-v2 veto D (h2), probe 1 S05: an instruction's means is the bracket Heath prints at the same words in another
  -- proposition. Allowed beneath, never required: "bisected" [I. 10] (I.12, I.16), "at right angles" [I. 11] (I.13,
  -- I.46), "made equal to" and "cut off" [I. 3] (I.5, I.9, I.11, I.16, I.18, I.22), "equilateral triangle ...
  -- constructed" [I. 1] (I.2, I.10, I.11). The records list none of these as departures (CS6 row 105).
  -- Probe 2 S18: the postulates too. A circle "be described" [Post. 3] (I.1, I.2, I.3, I.12), so I.22's two circles,
  -- where Heath prints none, are Euclid's means (CS row 218). "be joined" [Post. 1] and "be produced" [Post. 2] are
  -- required above, which allows them already. A listed departure that this allows is no finding, so E05 calls its
  -- key stale: the h2 rule is checked against every record.
  if containsSub low "let " then
    if containsSub low "bisected" then opt := pushUniq opt "Prop10"
    if containsSub low "at right angles" then opt := pushUniq opt "Prop11"
    if containsSub low "made equal to" || containsSub low "cut off" then opt := pushUniq opt "Prop3"
    if containsSub low "equilateral triangle" && containsSub low "constructed" then opt := pushUniq opt "Prop1"
    if containsSub low "circle" && containsSub low "be described" then opt := pushUniq opt "Postulate3"

  return (req, opt)

/-- Probe 2 S23 (GATE-v2 veto D, "Not a departure" (b): Euclid's own reason put into the edition's notation; TRIAGE.md
    S23; R655.8). The statements write a right angle as the one right angle `∟`, and Postulate 4 is the axiom that
    makes a right angle in the sense of Definition I.10 (`IsRightAngle`) that `∟`. So Postulate4 is allowed beneath,
    never required, at a sentence where Heath prints [Def. 10] (I.11, I.13), and at the sentence after it when that
    one prints no bracket of its own: the conclusion Euclid draws from it (I.12, "Therefore CH has been drawn
    perpendicular ..."). Where Heath prints [Post. 4] (I.14, I.15) his bracket requires it, as before. `prevRaw` is the
    sentence before `raw`, "" for the first. A listed departure that this allows is no finding, so E05 calls its key
    stale (CS row 223 drops the three). Public for its test (`fixes/s23-test.lean`). -/
def notationAllowedCites (prevRaw raw : String) : Array String :=
  let own := extractHeathBracketCites #[raw]
  let prior := extractHeathBracketCites #[prevRaw]
  if own.contains "IsRightAngle" || (own.isEmpty && prior.contains "IsRightAngle") then #["Postulate4"] else #[]

/-- `parts` occur in `s` in this order, each after the end of the one before. -/
private def seqIn (s : String) (parts : List String) : Bool := Id.run do
  let hay := s.toList.toArray
  let mut pos := 0
  for p in parts do
    match findSubFrom hay p.toList.toArray pos with
    | some i => pos := i + p.length
    | none => return false
  return true

/-- The words of `raw` that are point labels: two or more capitals and nothing else (`AB`, `CDB`). -/
private def labelWords (raw : String) : Array String := Id.run do
  let mut out : Array String := #[]
  let mut cur : String := ""
  for c in raw.toList do
    if c.isAlpha then
      cur := cur.push c
    else
      if cur.length ≥ 2 && cur.toList.all Char.isUpper then
        out := out.push cur
      cur := ""
  if cur.length ≥ 2 && cur.toList.all Char.isUpper then
    out := out.push cur
  return out

/-- I.5 stated as the reason: the clause after "since " says that two straight lines with one end P in common are
    equal (PX and PY, as "CB is equal to DB", "the side AB is equal to AD"), and the first two angles the sentence
    names are the angles at X and at Y of the triangle PXY ("the angle CDB is also equal to the angle DCB", I.7;
    "the angle ADB is equal to the angle ABD", I.18). Anything else is not recognised. -/
private def isoscelesStated (raw : String) : Bool := Id.run do
  let txt := wsCollapse raw
  if !containsSub txt.toLower "equal to the angle" then return false
  let some i := findSubFrom txt.toList.toArray "since ".toList.toArray 0 | return false
  let rest := String.ofList (txt.toList.drop (i + 6))
  let clause := (((rest.splitOn ",").headD "").splitOn ";").headD ""
  if !containsSub clause "is equal to" then return false
  let segs := (labelWords clause).filter (·.length == 2)
  let angles := (labelWords txt).filter (·.length == 3)
  if segs.size != 2 || angles.size < 2 then return false
  let s1 := segs[0]!.toList
  let s2 := segs[1]!.toList
  let shared := s1.filter (fun c => s2.contains c)
  if shared.length != 1 then return false
  let p := shared.head!
  let x := (s1.filter (fun c => c != p)).head!
  let y := (s2.filter (fun c => c != p)).head!
  if x == y then return false
  let a1 := angles[0]!.toList
  let a2 := angles[1]!.toList
  let ofPXY := fun (a : List Char) =>
    a.all (fun c => c == p || c == x || c == y) && a.contains p && a.contains x && a.contains y
  return ofPXY a1 && ofPXY a2 && ((a1[1]! == x && a2[1]! == y) || (a1[1]! == y && a2[1]! == x))

/-- R657 (the owner, 26 Nov 2026; probe 2, with S23): "a citation of a proposition that Euclid's own sentence states as
    its reason, though Heath prints no bracket, does not count as a departure". At a sentence that prints no bracket of
    its own, a proposition is allowed beneath, never required, when the sentence states its hypothesis and draws its
    conclusion in the words below; for I.27 the hypothesis may stand in the sentence before (`prevRaw`), as I.30's
    "and they are alternate. Therefore AB is parallel to CD." The rows are the only ones: a proposition not here, or
    words that do not match, keep a listed citation a departure (fail closed).
    - I.4: "the two sides ... are equal to the two sides ...", "the angle ... equal to the angle ...", then "therefore
      the base" or "therefore the triangle", with no "equal to the base" among the givens (that is I.8's) (I.5, I.6);
    - I.5: `isoscelesStated` (I.7, I.18);
    - I.20: "since", "in the triangle", "the two sides", "are greater than" (I.21);
    - I.27: a sentence "therefore ... parallel to ...", with "equal to the angle" then "alternate" in it or in the
      sentence before (I.30);
    - I.34: "since", "is a parallelogram", "diameter", "the triangle", "is equal to the triangle" (I.43).
    A listed departure that this allows is no finding, so E05 calls its key stale (CS row 223 drops the seven).
    Public for its test (`fixes/s23-stated-test.lean`). -/
def statedReasonCites (prevRaw raw : String) : Array String := Id.run do
  if !(extractHeathBracketCites #[raw]).isEmpty then return #[]
  let low := (wsCollapse raw).toLower
  let prevLow := (wsCollapse prevRaw).toLower
  let mut out : Array String := #[]
  let sas := ["the two sides", "are equal to the two sides", "the angle", "equal to the angle"]
  if (seqIn low (sas ++ ["therefore the base"]) || seqIn low (sas ++ ["therefore the triangle"])) &&
      !containsSub ((low.splitOn "equal to the angle").headD "") "equal to the base" then
    out := out.push "Prop4"
  if isoscelesStated raw then
    out := out.push "Prop5"
  if seqIn low ["since", "in the triangle", "the two sides", "are greater than"] then
    out := out.push "Prop20"
  if low.startsWith "therefore " && containsSub low " parallel to " &&
      (seqIn low ["equal to the angle", "alternate"] || seqIn prevLow ["equal to the angle", "alternate"]) then
    out := out.push "Prop27"
  if seqIn low ["since", "is a parallelogram", "diameter", "the triangle", "is equal to the triangle"] then
    out := out.push "Prop34"
  return out

/-- R658 item 5 (the owner, 26 Nov 2026): "a citation Heath brackets at its first use only is not a listed departure"
    (as R642.7), R642.8's figure facts staying. At a sentence that prints no bracket of its own, a theorem of Book I
    whose bracket Heath prints at an earlier sentence of the same proof (`earlier`: the sentences before `raw`) is
    allowed beneath, never required: the same proposition applied again (I.5's second I.4, I.7's second I.5, I.21's
    second I.20, I.43's second I.34). Not a problem (I.1-3, 9-12, 22, 23, 31, 42, 44-46): its later use is a
    construction, which (h2) judges, so I.47's `Prop46.square_eq` under "And the square BDEC is described" stays a
    departure; not a bracket printed only later in the proof, or only in another proposition, so R642.8's figure facts
    (I.30, I.17) and I.39's and I.40's I.31 stay. Public for its test (`fixes/s23-firstuse-test.lean`). -/
def firstUseCites (earlier : Array String) (raw : String) : Array String := Id.run do
  if !(extractHeathBracketCites #[raw]).isEmpty then return #[]
  let problems : List Nat := [1, 2, 3, 9, 10, 11, 12, 22, 23, 31, 42, 44, 45, 46]
  let mut out : Array String := #[]
  for e in earlier do
    for c in extractHeathBracketCites #[e] do
      if let some k := matchPrefixNat c "Prop" then
        if !problems.contains k && !out.contains c then
          out := out.push c
  return out

private structure E05SentenceException where
  propNum : Nat
  subNorm : String
  omitReq : Option String := none
  allowOpt : Option String := none

private def e05Exceptions : Array E05SentenceException := #[
  -- I.36 Heath vol. 1, p. 331 bracket erratum [I. 34] / unmarked I.34 step
  { propNum := 36, subNorm := "Therefore EBCH is a parallelogram. [I. 34]", omitReq := some "Prop34" },
  { propNum := 36, subNorm := "while FG is equal to EH,", allowOpt := some "Prop34" },
  -- I.48 Heath vol. 1, pp. 348-349 / I.48 pp. 368-369 four Prop46 citations
  { propNum := 48, subNorm := "Since DA is equal to AB, the square on DA is also equal to the square on AB.", allowOpt := some "Prop46" },
  { propNum := 48, subNorm := "But the square on DC is equal to the squares on DA, AC, for the angle DAC is right;", allowOpt := some "Prop46" }
]

private def canonCiteFromFull (full : String) (ownNum : Nat) : Option (String × Bool) :=
  match full.splitOn "." with
  | "Elements" :: "BookI" :: propSeg :: _ =>
    if let some k := matchPrefixNat propSeg "Prop" then
      if k == ownNum then none else some (s!"Prop{k}", true)
    else none
  | "Elements" :: rest =>
    let candSegs := match rest with
      | ["Tacit", s] => [s]
      | ["Tacit", s, _] => [s]
      | [s] => [s]
      | [s, _] => [s]
      | _ => []
    candSegs.findSome? fun s =>
      if let some k := matchPrefixNat s "Postulate" then some (s!"Postulate{k}", true)
      else if let some k := matchPrefixNat s "CommonNotion" then some (s!"CommonNotion{k}", false)
      else if let some k := matchPrefixNat s "Definition" then some (s!"Definition{k}", false)
      else if s == "IsRightAngle" then some ("IsRightAngle", false)
      else if s == "Parallel" || s == "AreParallel" then some ("Parallel", false)
      else none
  | _ => none

/-- e05sim (vm-cs8's nine standing findings, I.14 to I.47; the owner's ruling on the rule): the column of `have` when a
    code line starts, after its indentation and an optional bullet `·`, with `have `; none for any other line (`obtain`,
    `intro`, `fun`, a statement's binder). -/
private def haveColumn? (code : String) : Option Nat := Id.run do
  let cs := code.toList
  let lead := (cs.takeWhile (· == ' ')).length
  let mut rest := cs.drop lead
  let mut col := lead
  if rest.head? == some '·' then
    let sp := ((rest.drop 1).takeWhile (· == ' ')).length
    if sp == 0 then return none
    rest := rest.drop (1 + sp)
    col := lead + 1 + sp
  if rest.take 5 == "have ".toList then return some col else return none

/-- e05sim: the file lines of the local `have` bound at file line `bLine` of the proof body (`codeLines` as
    `segmentProofRuns` gives them, file line `baseFileLine` first): that line, then every later code line indented
    more than its `have`, up to the first code line that is not (lines with no code are passed over). None when
    `bLine` is not a `have` line of the body. -/
private def haveBodyLines? (codeLines : Array String) (baseFileLine bLine : Nat) : Option (Array Nat) := Id.run do
  if bLine ≤ baseFileLine then return none
  let idx := bLine - baseFileLine
  if idx ≥ codeLines.size then return none
  let some hc := haveColumn? codeLines[idx]! | return none
  let mut out : Array Nat := #[bLine]
  let mut k := idx + 1
  while k < codeLines.size do
    let cl := codeLines[k]!
    if lineCodeHasNonBullet cl then
      if (cl.toList.takeWhile (· == ' ')).length ≤ hc then break
      out := out.push (baseFileLine + k)
    k := k + 1
  return some out

/-- e05sim: the citations the Lean beneath a group (`grpCodeLines`) reaches through local `have`s. Each local name
    used on those lines, by the elaborator's variable id (`fvarUses`, `fvarBinders`, never by spelling), whose binder
    is a `have` line before the group's first code line, gives its body (`haveBodyLines?`); each name such a body uses
    gives its own, in turn. The constants on the lines reached, canonical as beneath (`canonCiteFromFull`, the
    proposition's own number left out). A `have` bound within the group, and a name bound by `obtain`, `intro` or the
    statement, give nothing. `evalFindings` lets these satisfy only what a sentence inherits by "Similarly" or "for the
    same reason" (`backReferenceCites`), never its own bracket or instruction. -/
private def helperCites (ei : PropElabInfo) (codeLines : Array String) (baseFileLine ownNum : Nat)
    (grpCodeLines : Array Nat) : Array String := Id.run do
  if grpCodeLines.isEmpty then return #[]
  let first := grpCodeLines.foldl min grpCodeLines[0]!
  let mut grpSet : Std.HashSet Nat := {}
  for ln in grpCodeLines do grpSet := grpSet.insert ln
  let mut bodyOf : Std.HashMap String (Array Nat) := {}
  for b in ei.fvarBinders do
    if b.line < first && !bodyOf.contains b.fid then
      if let some body := haveBodyLines? codeLines baseFileLine b.line then
        bodyOf := bodyOf.insert b.fid body
  let mut queue : Array String := #[]
  for fu in ei.fvarUses do
    if grpSet.contains fu.line then queue := queue.push fu.fid
  let mut seen : Std.HashSet String := {}
  let mut reached : Std.HashSet Nat := {}
  let mut i := 0
  while i < queue.size do
    let fid := queue[i]!
    i := i + 1
    if !seen.contains fid then
      seen := seen.insert fid
      if let some body := bodyOf[fid]? then
        let mut bodySet : Std.HashSet Nat := {}
        for ln in body do
          bodySet := bodySet.insert ln
          reached := reached.insert ln
        for fu in ei.fvarUses do
          if bodySet.contains fu.line && !seen.contains fu.fid then queue := queue.push fu.fid
  let mut out : Array String := #[]
  for cr in ei.constRefs do
    if reached.contains cr.line then
      if let some (c, _) := canonCiteFromFull cr.name ownNum then
        if !out.contains c then out := out.push c
  return out

private structure EuclidSentence where
  sentNum : Nat
  fileLine : Nat
  lastDashLine : Nat
  rawText : String
  textNorm : String
  codeLines : Array Nat := #[]
  deriving Inhabited

private def isEuclidAbbrevBeforeDot (cs : Array Char) (dotIdx : Nat) : Bool := Id.run do
  if dotIdx == 0 then return false
  let mut i := dotIdx
  while i > 0 && cs[i - 1]!.isAlpha do i := i - 1
  let word := String.ofList (cs.extract i dotIdx).toList
  if word.isEmpty then return false
  if ["Post", "Def", "Prop", "Cor", "Por", "vol", "p", "pp", "cf"].contains word then
    return true
  if word == "Q" then
    return true
  if word == "E" then
    let before := trimStr (String.ofList (cs.extract 0 i).toList)
    if before.endsWith "Q." then return true
  if word == "C" then
    let mut k := dotIdx + 1
    while k < cs.size && cs[k]! == ' ' do k := k + 1
    if k + 1 < cs.size && cs[k]! == 'N' && cs[k + 1]! == '.' then return true
  return false

private def attachTrailingHeathBrackets (cs : Array Char) (startAfterPunct : Nat) : Nat := Id.run do
  let mut endIdx := startAfterPunct
  let mut scan := endIdx
  while scan < cs.size do
    let mut wsEnd := scan
    while wsEnd < cs.size && cs[wsEnd]! == ' ' do wsEnd := wsEnd + 1
    if wsEnd < cs.size && cs[wsEnd]! == '[' then
      let mut closeB := wsEnd + 1
      while closeB < cs.size && cs[closeB]! != ']' do closeB := closeB + 1
      if closeB < cs.size then
        endIdx := closeB + 1
        scan := endIdx
        continue
    break
  return endIdx

private def startsWithAt (cs : Array Char) (idx : Nat) (pat : String) : Bool := Id.run do
  let ps := pat.toList.toArray
  if idx + ps.size > cs.size then return false
  for k in [:ps.size] do
    if cs[idx + k]! != ps[k]! then return false
  return true

/-- Split the complete fidelity-order `--` comment stream of a proof body into numbered
    Euclid sentences, then map each Lean code line to the carrying sentence span. Also returned (S5 review E05 F1):
    the code lines before the first sentence, which no sentence carries. -/
private def extractProofSentences (body : String) (baseFileLine : Nat) :
    Except String (Array EuclidSentence × Array Nat) := do
  let sc ← Fidelity.scan body
  let dashSet := dashCommentLineSet body sc
  let rawLines := ((body.replace "\r\n" "\n").splitOn "\n").toArray
  let codeStr := String.ofList sc.code.toList
  let codeLines := ((codeStr.replace "\r\n" "\n").splitOn "\n").toArray
  let mut cs : Array Char := #[]
  let mut cLines : Array Nat := #[]
  let mut bodyCodeLines : Array Nat := #[]
  for idx in [:rawLines.size] do
    let rLn := rawLines[idx]!
    let cLn := if idx < codeLines.size then codeLines[idx]! else ""
    let hasCode := lineCodeHasNonBullet cLn
    let isDash := !hasCode && dashSet.contains idx && lineStartsWithDashComment rLn
    let fileLn := baseFileLine + idx
    if isDash then
      let piece := trimStr (stripDashPrefix rLn)
      if !piece.isEmpty then
        if !cs.isEmpty then
          cs := cs.push ' '
          cLines := cLines.push fileLn
        for ch in piece.toList do
          cs := cs.push ch
          cLines := cLines.push fileLn
    else if hasCode then
      bodyCodeLines := bodyCodeLines.push fileLn

  if cs.isEmpty then return (#[], #[])

  let mut out : Array EuclidSentence := #[]
  let mut nextNum : Nat := 1
  let mut segStart : Nat := 0
  let mut bDepth : Nat := 0
  let mut pDepth : Nat := 0
  let mut inQ := false
  let mut i : Nat := 0
  while i < cs.size do
    let c := cs[i]!
    if c == '"' then
      inQ := !inQ
    else if !inQ then
      if c == '[' then bDepth := bDepth + 1
      else if c == ']' && bDepth > 0 then bDepth := bDepth - 1
      else if c == '(' then pDepth := pDepth + 1
      else if c == ')' && pDepth > 0 then pDepth := pDepth - 1
      else if bDepth == 0 && pDepth == 0 && (c == '.' || c == '?' || c == '!' || c == ';') then
        let atEndOrSpace := i + 1 >= cs.size || cs[i + 1]! == ' '
        let doSplit ←
          if c == ';' then
            if atEndOrSpace then
              let endIdx := attachTrailingHeathBrackets cs (i + 1)
              let mut peek := endIdx
              while peek < cs.size && cs[peek]! == ' ' do peek := peek + 1
              let nextCapWord := peek + 1 < cs.size && cs[peek]!.isUpper && cs[peek + 1]!.isLower
              pure (if startsWithAt cs peek "I say " || startsWithAt cs peek "[I say " || nextCapWord then some endIdx else none)
            else pure none
          else
            if atEndOrSpace && (c != '.' || !isEuclidAbbrevBeforeDot cs i) then
              pure (some (attachTrailingHeathBrackets cs (i + 1)))
            else pure none
        if let some endIdx := doSplit then
          let mut firstNonWs := segStart
          while firstNonWs < endIdx && cs[firstNonWs]! == ' ' do firstNonWs := firstNonWs + 1
          if firstNonWs < endIdx then
            let raw := trimStr (String.ofList (cs.extract firstNonWs endIdx).toList)
            if !raw.isEmpty then
              let mut lastNonWs := endIdx - 1
              while lastNonWs > firstNonWs && cs[lastNonWs]! == ' ' do lastNonWs := lastNonWs - 1
              out := out.push {
                sentNum := nextNum
                fileLine := cLines.getD firstNonWs baseFileLine
                lastDashLine := cLines.getD lastNonWs (cLines.getD firstNonWs baseFileLine)
                rawText := raw
                textNorm := Fidelity.norm raw
              }
              nextNum := nextNum + 1
          i := endIdx
          while i < cs.size && cs[i]! == ' ' do i := i + 1
          segStart := i
          continue
    i := i + 1
  if segStart < cs.size then
    let mut firstNonWs := segStart
    while firstNonWs < cs.size && cs[firstNonWs]! == ' ' do firstNonWs := firstNonWs + 1
    if firstNonWs < cs.size then
      let raw := trimStr (String.ofList (cs.extract firstNonWs cs.size).toList)
      if !raw.isEmpty then
        let mut lastNonWs := cs.size - 1
        while lastNonWs > firstNonWs && cs[lastNonWs]! == ' ' do lastNonWs := lastNonWs - 1
        out := out.push {
          sentNum := nextNum
          fileLine := cLines.getD firstNonWs baseFileLine
          lastDashLine := cLines.getD lastNonWs (cLines.getD firstNonWs baseFileLine)
          rawText := raw
          textNorm := Fidelity.norm raw
        }

  if out.isEmpty then return (#[], #[])

  -- Map each code line strictly after the first sentence's start to its carrying sentence
  -- (the last sentence whose first `--` line precedes that code line). S5 review E05 F1: a code line before the
  -- first sentence's start has no carrying sentence; it is returned apart (`evalFindings` judges it), never dropped.
  let mut codeBuckets : Array (Array Nat) := Array.replicate out.size #[]
  let mut leadCode : Array Nat := #[]
  for codeLn in bodyCodeLines do
    let mut owner? : Option Nat := none
    for idx in [:out.size] do
      if out[idx]!.fileLine < codeLn then
        owner? := some idx
      else
        break
    if let some k := owner? then
      codeBuckets := codeBuckets.set! k ((codeBuckets[k]!).push codeLn)
    else
      leadCode := leadCode.push codeLn

  let mut mapped : Array EuclidSentence := #[]
  for idx in [:out.size] do
    mapped := mapped.push { out[idx]! with codeLines := codeBuckets[idx]! }
  return (mapped, leadCode)

private def isSubscriptOrDigit (c : Char) : Bool :=
  c.isDigit || (c.toNat >= 0x2080 && c.toNat <= 0x2089)

private def isGeomPointLabelTok (tok : String) : Bool :=
  let cs := tok.toList
  match cs with
  | [] => false
  | c0 :: rest => c0.isUpper && rest.all (fun c => c.isUpper || isSubscriptOrDigit c)

private def splitLabelToPoints (tok : String) : Array String := Id.run do
  let cs := tok.toList.toArray
  let mut out : Array String := #[]
  let mut i := 0
  while i < cs.size do
    if cs[i]!.isUpper then
      let mut j := i + 1
      while j < cs.size && isSubscriptOrDigit cs[j]! do j := j + 1
      out := out.push (String.ofList (cs.extract i j).toList)
      i := j
    else
      i := i + 1
  return out

private def tokenizeSettingOutClause? (rawClause : String) : Option (Array String) := Id.run do
  let mut s := trimStr (wsCollapse rawClause)
  if s.isEmpty then return none
  if s.endsWith "." || s.endsWith ";" then
    s := trimStr (String.ofList s.toList.dropLast)
  if s.isEmpty then return none
  let badPunct : List Char := ['.', ';', '?', '!', ':', '(', ')', '[', ']', '"', '\'', '‘', '’']
  let mut toks : Array String := #[]
  let mut cur : Array Char := #[]
  for c in s.toList do
    if badPunct.contains c then return none
    if c.isWhitespace then
      if !cur.isEmpty then
        toks := toks.push (String.ofList cur.toList)
        cur := #[]
    else if c == ',' then
      if !cur.isEmpty then
        toks := toks.push (String.ofList cur.toList)
        cur := #[]
      toks := toks.push ","
    else
      cur := cur.push c
  if !cur.isEmpty then
    toks := toks.push (String.ofList cur.toList)
  if toks.isEmpty then none else some toks

private abbrev SOState := Nat × Array String
private abbrev SOParser := Array String → SOState → Option SOState

private def soLits (ws : List String) : SOParser := fun toks (pos, pts) => Id.run do
  let mut p := pos
  for w in ws do
    if h : p < toks.size then
      if toks[p].toLower != w then return none
      p := p + 1
    else
      return none
  return some (p, pts)

private def soOpt (pa : SOParser) : SOParser := fun toks st =>
  match pa toks st with
  | some st' => some st'
  | none => some st

private def soSeq (ps : List SOParser) : SOParser := fun toks st =>
  ps.foldlM (fun cur p => p toks cur) st

private def soAlt (ps : List SOParser) : SOParser := fun toks st => Id.run do
  for p in ps do
    if let some st' := p toks st then
      return some st'
  return none

private def soLabel (allowI : Bool := false) : SOParser := fun toks (pos, pts) =>
  if h : pos < toks.size then
    let tok := toks[pos]
    if isGeomPointLabelTok tok && (allowI || tok != "I") then
      some (pos + 1, pts ++ splitLabelToPoints tok)
    else none
  else none

private def soSinglePointLabel (allowI : Bool := true) : SOParser := fun toks (pos, pts) =>
  if h : pos < toks.size then
    let tok := toks[pos]
    if isGeomPointLabelTok tok && (allowI || tok != "I") then
      let ps := splitLabelToPoints tok
      if ps.size == 1 then some (pos + 1, pts ++ ps) else none
    else none
  else none

private def soLabelList : SOParser := fun toks st => do
  let mut cur ← soLabel false toks st
  for _ in [:3] do
    match soSeq [soLits [","], soLabel false] toks cur with
    | some nxt => cur := nxt
    | none => break
  match soSeq [soOpt (soLits [","]), soLits ["and"], soLabel false] toks cur with
  | some nxt => pure nxt
  | none => pure cur

private def soDone : SOParser := fun toks st =>
  if st.1 == toks.size then some st else none

private def soClauseI13 : SOParser :=
  soSeq [
    soLits ["let", "any", "straight", "line"], soLabel false,
    soLits ["set", "up", "on", "the", "straight", "line"], soLabel false,
    soLits ["make", "the", "angles"], soLabel false, soLits [","], soLabel false,
    soDone
  ]

private def soClauseI27 : SOParser :=
  soSeq [
    soLits ["let", "the", "straight", "line"], soLabel false,
    soLits ["falling", "on", "the", "two", "straight", "lines"], soLabel false, soLits [","], soLabel false,
    soLits ["make", "the", "alternate", "angles"], soLabel false, soLits [","], soLabel false,
    soLits ["equal", "to", "one", "another"],
    soDone
  ]

private def soClauseInTriangle : SOParser :=
  soSeq [
    soLits ["in", "the", "triangle"], soLabel false,
    soLits ["let", "the", "square", "on", "one", "side"], soLabel false,
    soLits ["be", "equal", "to", "the", "squares", "on", "the", "sides"], soLabel false, soLits [","], soLabel false,
    soDone
  ]

private def soClauseAbout : SOParser :=
  soSeq [
    soLits ["about"], soLabel false,
    soLits ["let"], soLabel false, soLits [","], soLabel false,
    soLits ["be", "parallelograms"],
    soOpt (soSeq [soLits [",", "and"], soLabel false, soLits [","], soLabel false, soLits ["the", "so-called", "complements"]]),
    soDone
  ]

private def soClauseHave : SOParser :=
  soAlt [
    soSeq [
      soLits ["let", "the", "parallelogram"], soLabel false,
      soLits ["have", "the", "same", "base"], soLabel false,
      soLits ["with", "the", "triangle"], soLabel false,
      soOpt (soSeq [soLits [",", "and", "let", "it", "be", "in", "the", "same", "parallels"], soLabel false, soLits [","], soLabel false]),
      soDone
    ],
    soSeq [
      soLits ["let", "them", "have", "the", "base"], soLabel false,
      soLits ["equal", "to", "the", "base"], soLabel false,
      soDone
    ],
    soSeq [
      soLits ["let", "them", "also", "have", "one", "side", "equal", "to", "one", "side", ",",
              "first", "that", "adjoining", "the", "equal", "angles", ",", "namely"],
      soLabel false, soLits ["to"], soLabel false,
      soDone
    ]
  ]

private def soSubject : SOParser :=
  soAlt [
    soSeq [soLits ["each", "of", "the", "straight", "lines"], soLabelList],
    soSeq [soLits ["the", "straight", "lines"], soLabelList],
    soSeq [soLits ["the", "straight", "line"], soLabel false],
    soSeq [soLits ["the", "angle"], soLabel false],
    soSeq [soLits ["the", "base"], soLabel false],
    soLabelList
  ]

private def soPointQual : SOParser :=
  soOpt (soAlt [
    soLits ["which", "is", "not", "on", "it"],
    soLits ["on", "it"]
  ])

private def soPredicate : SOParser :=
  soAlt [
    soLits ["a", "right-angled", "triangle"],
    soLits ["an", "isosceles", "triangle"],
    soLits ["the", "given", "triangle"],
    soLits ["a", "given", "triangle"],
    soLits ["a", "triangle"],
    soLits ["equal", "triangles"],
    soLits ["two", "triangles"],
    soLits ["triangles"],
    soLits ["a", "parallelogrammic", "area"],
    soLits ["the", "given", "parallelogram"],
    soLits ["a", "given", "parallelogram"],
    soLits ["a", "parallelogram"],
    soLits ["two", "parallelograms"],
    soLits ["parallelograms"],
    soLits ["the", "two", "given", "unequal", "straight", "lines"],
    soLits ["the", "two", "given", "straight", "lines"],
    soLits ["the", "given", "finite", "straight", "line"],
    soLits ["the", "given", "infinite", "straight", "line"],
    soLits ["the", "given", "straight", "line"],
    soLits ["a", "finite", "straight", "line"],
    soLits ["an", "infinite", "straight", "line"],
    soLits ["a", "given", "straight", "line"],
    soLits ["a", "straight", "line"],
    soLits ["two", "straight", "lines"],
    soLits ["straight", "lines"],
    soSeq [soLits ["the", "given", "point"], soPointQual],
    soSeq [soLits ["a", "given", "point"], soPointQual],
    soSeq [soLits ["a", "point"], soPointQual],
    soLits ["two", "points"],
    soLits ["the", "given", "rectilineal", "angle"],
    soLits ["a", "given", "rectilineal", "angle"],
    soLits ["two", "angles"],
    soLits ["angles"],
    soLits ["the", "given", "rectilineal", "figure"],
    soLits ["a", "given", "rectilineal", "figure"],
    soLits ["the", "given", "circle"],
    soLits ["a", "given", "circle"],
    soLits ["a", "circle"],
    soLits ["two", "circles"],
    soLits ["the", "given", "square"],
    soLits ["a", "given", "square"],
    soLits ["a", "square"],
    soSeq [soLits ["parallel", "to"], soLabel false],
    soLits ["the", "greater", "of", "them"],
    soSeq [soLits ["greater", "than", "the", "base"], soLabel false],
    soSeq [soLits ["greater", "than", "the", "angle", "at"], soSinglePointLabel true]
  ]

private def soLetBeCont : SOParser :=
  soAlt [
    -- Base / parallels / side descriptors (I.35-I.40)
    soSeq [soOpt (soLits ["which", "are"]), soLits ["on", "the", "same", "base"], soLabel false],
    soSeq [soOpt (soLits ["which", "are"]), soLits ["on", "equal", "bases"], soLabel false, soLits [","], soLabel false],
    soSeq [soOpt (soLits ["and"]), soLits ["in", "the", "same", "parallels"], soLabel false, soLits [","], soLabel false],
    soSeq [soOpt (soLits ["and"]), soLits ["on", "the", "same", "side"], soOpt (soLits ["of", "it"])],
    -- `having ...` hypothesis modifiers (I.04-I.06, I.08, I.18, I.19, I.24-I.26, I.47)
    soSeq [soLits ["having", "the", "angle"], soLabel false, soLits ["right"]],
    soSeq [soLits ["having", "the", "side"], soLabel false, soLits ["equal", "to", "the", "side"], soLabel false],
    soSeq [soLits ["having", "the", "side"], soLabel false, soLits ["greater", "than"], soOpt (soLits ["the", "side"]), soLabel false],
    soSeq [soLits ["having", "the", "angle"], soLabel false, soLits ["equal", "to", "the", "angle"], soLabel false],
    soSeq [soLits ["having", "the", "angle"], soLabel false, soLits ["greater", "than"], soOpt (soLits ["the", "angle"]), soLabel false],
    soSeq [
      soLits ["having", "the", "two", "sides"], soLabel false, soLits [","], soLabel false,
      soLits ["equal", "to", "the", "two", "sides"], soLabel false, soLits [","], soLabel false,
      soLits ["respectively", ",", "namely"], soLabel false, soLits ["to"], soLabel false,
      soOpt (soLits [","]), soLits ["and"], soLabel false, soLits ["to"], soLabel false,
      soOpt (soSeq [soLits [",", "and", "the", "angle"], soLabel false, soLits ["equal", "to", "the", "angle"], soLabel false])
    ],
    soSeq [
      soLits ["having", "the", "two", "angles"], soLabel false, soLits [","], soLabel false,
      soLits ["equal", "to", "the", "two", "angles"], soLabel false, soLits [","], soLabel false,
      soLits ["respectively", ",", "namely", "the", "angle"], soLabel false, soLits ["to", "the", "angle"], soLabel false,
      soOpt (soLits [","]), soLits ["and", "the", "angle"], soLabel false, soLits ["to", "the", "angle"], soLabel false
    ],
    -- Coordinated elliptical noun-phrase continuations (I.02, I.11, I.12, I.23, I.31, I.34, I.42-I.45)
    soSeq [
      soAlt [soLits [",", "and"], soLits [","], soLits ["and"]],
      soAlt [
        soSeq [soLits ["the", "angle"], soLabel false, soLits ["the", "given", "rectilineal", "angle"]],
        soSeq [soLabel false, soLits ["the", "given", "straight", "line"]],
        soSeq [soLabel false, soLits ["the", "given", "point"], soPointQual],
        soSeq [soLabel false, soLits ["the", "point", "on", "it"]],
        soSeq [soLabel false, soLits ["the", "given", "rectilineal", "angle"]],
        soSeq [soLabel false, soLits ["the", "given", "triangle"]],
        soSeq [soLabel false, soLits ["its", "diameter"]]
      ]
    ],
    -- Permitted `and let ...` continuations (I.03, I.16, I.24, I.32)
    soSeq [soLits [",", "and", "let"], soLabel false, soLits ["be", "the", "greater", "of", "them"]],
    soSeq [soLits [",", "and", "let", "one", "side", "of", "it"], soLabel false, soLits ["be", "produced", "to"], soSinglePointLabel true],
    soSeq [soLits [",", "and", "let", "the", "angle", "at"], soSinglePointLabel true, soLits ["be", "greater", "than", "the", "angle", "at"], soSinglePointLabel true]
  ]

private def soClauseLetBe : SOParser := fun toks st0 => do
  let mut cur ← soSeq [soLits ["let"], soSubject, soLits ["be"], soPredicate] toks st0
  for _ in [:8] do
    if cur.1 == toks.size then break
    match soLetBeCont toks cur with
    | some nxt =>
      if nxt.1 <= cur.1 then break
      cur := nxt
    | none => break
  soDone toks cur

-- I.5's setting-out calls the given ABC isosceles; the predicate still consumes
-- the whole clause and the existing elaborated point test still guards each join.
private def soClauseIsosceles : SOParser :=
  soSeq [soLits ["let"], soLabel false, soLits ["be", "an", "isosceles", "triangle", "having", "the", "side"],
    soLabel false, soLits ["equal", "to", "the", "side"], soLabel false, soDone]

/-- Hole 5: total-consuming parser for complete approved Book I setting-out clauses
    (and strictly bounded I.13 / I.27 forms). Points are collected ONLY from matched
    figure label slots; any unmatched tail or construction clause refuses the exemption. -/
private def parseSettingOutClausePts? (rawClause : String) : Option (Array String) := do
  let toks ← tokenizeSettingOutClause? rawClause
  let st1 ← soOpt (soAlt [soLits ["for", ","], soLits ["for"]]) toks (0, #[])
  let st2 ← soOpt (soLits ["and"]) toks st1
  let (_, pts) ← soAlt [
    soClauseI13,
    soClauseI27,
    soClauseInTriangle,
    soClauseAbout,
    soClauseHave,
    soClauseIsosceles,
    soClauseLetBe
  ] toks st2
  if pts.isEmpty then none else some pts

/-- Hole 6: total-consuming grammar for the 8 approved Euclid Book I `thus it is required to ...`
    specification clauses (I.12, I.22, I.23, I.31, I.42, I.44, I.45, I.46). Every alternative ends
    with `soDone`, rejecting any appended construction tail or arbitrary text. -/
private def soClauseRequiredTo : SOParser :=
  soSeq [
    soLits ["thus", "it", "is", "required", "to"],
    soAlt [
      -- I.12
      soSeq [
        soLits ["draw", "to", "the", "given", "infinite", "straight", "line"], soLabel false,
        soLits [",", "from", "the", "given", "point"], soSinglePointLabel true,
        soLits ["which", "is", "not", "on", "it", ",", "a", "perpendicular", "straight", "line"],
        soDone
      ],
      -- I.22
      soSeq [
        soLits ["construct", "a", "triangle", "out", "of", "straight", "lines", "equal", "to"],
        soLabelList,
        soDone
      ],
      -- I.23
      soSeq [
        soLits ["construct", "on", "the", "given", "straight", "line"], soLabel false,
        soLits [",", "and", "at", "the", "point"], soSinglePointLabel true,
        soLits ["on", "it", ",", "a", "rectilineal", "angle", "equal", "to", "the", "given", "rectilineal", "angle"],
        soLabel false,
        soDone
      ],
      -- I.31
      soSeq [
        soLits ["draw", "through", "the", "point"], soSinglePointLabel true,
        soLits ["a", "straight", "line", "parallel", "to", "the", "straight", "line"], soLabel false,
        soDone
      ],
      -- I.42
      soSeq [
        soLits ["construct", "in", "the", "rectilineal", "angle"], soLabel false,
        soLits ["a", "parallelogram", "equal", "to", "the", "triangle"], soLabel false,
        soDone
      ],
      -- I.44
      soSeq [
        soLits ["apply", "to", "the", "given", "straight", "line"], soLabel false,
        soLits [",", "in", "an", "angle", "equal", "to", "the", "angle"], soLabel false,
        soLits [",", "a", "parallelogram", "equal", "to", "the", "given", "triangle"], soLabel false,
        soDone
      ],
      -- I.45
      soSeq [
        soLits ["construct", ",", "in", "the", "given", "angle"], soLabel false,
        soLits [",", "a", "parallelogram", "equal", "to", "the", "rectilineal", "figure"], soLabel false,
        soDone
      ],
      -- I.46
      soSeq [
        soLits ["describe", "a", "square", "on", "the", "straight", "line"], soLabel false,
        soDone
      ]
    ]
  ]

private def parseRequiredToClauseOk (rawClause : String) : Bool :=
  match tokenizeSettingOutClause? rawClause with
  | none => false
  | some toks => (soClauseRequiredTo toks (0, #[])).isSome

private def parseSettingOutFigurePoints? (rawText : String) : Option (Std.HashSet String) := Id.run do
  if !(extractHeathBracketCites #[rawText]).isEmpty then return none
  let (impReq, _) := extractImplicitEuclidCites #[rawText]
  if !impReq.isEmpty then return none
  let rawClauses := ((rawText.splitOn ";").map trimStr |>.filter (!·.isEmpty)).toArray
  if rawClauses.isEmpty then return none
  let some pts0 := parseSettingOutClausePts? rawClauses[0]! | return none
  let mut pts : Std.HashSet String := {}
  for p in pts0 do pts := pts.insert p
  for idx in [1 : rawClauses.size] do
    let cl := rawClauses[idx]!
    let clLow := (wsCollapse cl).toLower
    if clLow.startsWith "thus it is required to " then
      if idx + 1 == rawClauses.size && parseRequiredToClauseOk cl then
        continue
      else
        return none
    else
      match parseSettingOutClausePts? cl with
      | some morePts =>
        for p in morePts do pts := pts.insert p
      | none => return none
  if pts.isEmpty then return none
  return some pts

/-! I1 step 27 (R387, R622.4; the captain, 25 Nov): a construction drawn for the eye. The unit's record lists, in
    `[[idle]]`, each sentence whose join or production does no work in the proof: `at` (the sentence's words, quoted
    from Heath's proof, matched as a passage's are) and `calls` ("Postulate 1 for CA", "Postulate 2 for BE produced").
    The Postulate 1 or 2 requirement those calls name is dropped for that sentence alone. Red: `idle_at` (no sentence
    holds `at`, or several do), `idle_malformed` (the table is not as `review/SCHEMA.md` gives it), `idle_called` (the
    Lean beneath still calls the postulate the record says is left out, and no other sentence there asks for it). -/

private structure IdleStep where
  at_ : String
  drops : Array String

private def idlePostulate? (call : String) : Option String :=
  let c := trimStr call
  let after := fun (pre : String) => trimStr (String.ofList (c.toList.drop pre.length))
  if c.startsWith "Postulate 1 for " && !(after "Postulate 1 for ").isEmpty then some "Postulate1"
  else if c.startsWith "Postulate 2 for " && !(after "Postulate 2 for ").isEmpty then some "Postulate2"
  else none

private def idleAnchor (atStr : String) : String := hashAnchor (if (trimStr atStr).isEmpty then "idle" else atStr)

private def readIdleSteps (recDoc : Base.Value) (recRel : String) : Array IdleStep × Array Finding := Id.run do
  let some v := valField? recDoc "idle" | return (#[], #[])
  let some entries := valList? v
    | return (#[], #[{ key := mkKey "idle_malformed" [idleAnchor ""], msg := s!"{recRel}: idle must be an array of tables" }])
  let mut out : Array IdleStep := #[]
  let mut fs : Array Finding := #[]
  for e in entries do
    let atStr := (valFieldStr? e "at").getD ""
    let callVals? := valField? e "calls" >>= valList?
    let callVals := callVals?.getD #[]
    let calls := callVals.filterMap valStr?
    let omits := calls.filterMap idlePostulate?
    let keysOk := ((valDict? e).getD #[]).all fun (k, _) => #["at", "calls", "uncarried"].contains k
    let uncarriedOk := match valField? e "uncarried" with
      | none => true
      | some (.bool _) => true
      | some _ => false
    if (valDict? e).isNone || (trimStr atStr).isEmpty || callVals?.isNone || calls.isEmpty ||
        calls.size != callVals.size || omits.size != calls.size || !keysOk || !uncarriedOk then
      fs := fs.push {
        key := mkKey "idle_malformed" [idleAnchor atStr]
        msg := s!"{recRel}: [[idle]] '{clipStr atStr 40}' needs a nonempty at and calls each 'Postulate 1 for …' or 'Postulate 2 for …' (keys at, calls, uncarried)"
      }
    else
      out := out.push { at_ := atStr, drops := omits.foldl (fun acc p => if acc.contains p then acc else acc.push p) #[] }
  return (out, fs)

def evalFindings (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO (Array Finding) := do
  let leanRel := s!"Elements/BookI/Prop{pad2 u.num}.lean"
  match ← readInput inp leanRel with
  | .error err =>
    let expectedMod := unitExpectedMod u
    let mut fs := #[err]
    if f.timedOutMods.contains expectedMod then
      fs := fs.push { key := s!"timeout:build:{expectedMod}", msg := s!"timeout: {expectedMod} build exceeded time limit" }
    if f.envAuditTimedOut then
      fs := fs.push { key := "timeout:env_audit", msg := "timeout: chain env probe exceeded time limit" }
    return fs
  | .ok _ => pure ()
  let pf : PropProofFacts := {
    timedOutMods := f.timedOutMods, failedBuildMods := f.failedBuildMods, builtModules := f.builtModules,
    envAuditTimedOut := f.envAuditTimedOut, envAuditErr? := f.envAuditErr?,
    propMetaMap := f.propMetaMap, propElabMap := f.propElabMap
  }
  let lp ← match ← loadPropProofRuns inp pf u with
    | .ok x => pure x
    | .error fs => return fs
  let body := proofBodyAfterDecl lp.leanTxt lp.pm
  let baseFileLine := if lp.pm.selEndLine == 0 then 1 else lp.pm.selEndLine
  let (sents, leadCode) ← match extractProofSentences body baseFileLine with
    | .ok ss => pure ss
    | .error err => return #[{ key := "scan", msg := err }]
  if sents.isEmpty then return #[{ key := "input_empty:euclid_sentences", msg := s!"{lp.leanRel}: no Euclid sentences to check" }]

  -- I1 step 27: the record's idle steps, each on the one sentence that holds its `at` (a record that cannot be read
  -- discharges nothing here; the listed check, `evalListedFindings`, reports it)
  let (idleSteps, idleFs) ← match ← readRecord inp lp.recRel false with
    | .ok d => pure (readIdleSteps d lp.recRel)
    | .error _ => pure (#[], #[])
  let mut idleFindings : Array Finding := idleFs
  let mut idleOmit : Std.HashMap Nat (Array (String × String)) := {}
  for st in idleSteps do
    let atNorm := Fidelity.norm st.at_
    let hits := sents.filter fun s => containsSub s.textNorm atNorm
    if hits.size != 1 then
      idleFindings := idleFindings.push {
        key := mkKey "idle_at" [idleAnchor st.at_]
        msg := s!"{lp.recRel}: [[idle]] at '{clipStr st.at_ 40}' is held by {hits.size} sentences of {lp.leanRel}, not one"
      }
    else
      let s := hits[0]!
      idleOmit := idleOmit.insert s.sentNum ((idleOmit.getD s.sentNum #[]) ++ st.drops.map (·, idleAnchor st.at_))

  -- Group consecutive sentences without intervening code into citation groups,
  -- while tracking setting-out status strictly per carrying sentence.
  let mut groups : Array (Array EuclidSentence × Array Nat × Option (Std.HashSet String × Array Nat)) := #[]
  let mut curSents : Array EuclidSentence := #[]
  let mut beforeConstruction : Bool := true
  for s in sents do
    let sPts? := if beforeConstruction then
        match parseSettingOutFigurePoints? s.rawText with
        | some pts => some (pts, s.codeLines)
        | none => do
          -- A setting-out can be the first clause of a longer Euclid sentence
          -- (I.5). Only joins actually beneath that clause receive permission.
          let run ← lp.runs.find? (fun r => r.dashFileLines.contains s.fileLine)
          let pts ← parseSettingOutFigurePoints? (" ".intercalate run.rawDashLines.toList)
          some (pts, run.fileLineNums)
      else none
    if sPts?.isNone || (parseSettingOutFigurePoints? s.rawText).isNone then
      beforeConstruction := false
    curSents := curSents.push s
    if !s.codeLines.isEmpty then
      groups := groups.push (curSents, s.codeLines, sPts?)
      curSents := #[]
  if !curSents.isEmpty then
    groups := groups.push (curSents, #[], none)

  let mut fs : Array Finding := idleFindings
  let mut previousBrackets : Array String := #[]
  -- S23: the sentence before this one, across groups, for the rubric's rule (b) and R657; and every earlier one, for
  -- R658.5 (`notationAllowedCites`, `statedReasonCites`, `firstUseCites`)
  let mut prevRaw : String := ""
  let mut earlierRaw : Array String := #[]
  for (grpSents, grpCodeLines, carryingSettingOutPts?) in groups do
    let mut runReqSet : Std.HashSet String := {}
    let mut runOptSet : Std.HashSet String := {}
    let mut sentReqs : Array (EuclidSentence × Array String) := #[]
    let mut grpIdle : Array (String × String) := #[]
    -- e05sim: per sentence, what it asks for by "Similarly" or "for the same reason" alone (`backReferenceCites`),
    -- not by its own bracket or instruction
    let mut grpInherited : Std.HashMap Nat (Array String) := {}

    for s in grpSents do
      let brackets := extractHeathBracketCites #[s.rawText]
      let backRefs := backReferenceCites s.rawText previousBrackets
      if !brackets.isEmpty then previousBrackets := brackets
      let (impReq, impOpt) := extractImplicitEuclidCites #[s.rawText]
      let inherited := backRefs.filter fun c => !brackets.contains c && !impReq.contains c
      if !inherited.isEmpty then grpInherited := grpInherited.insert s.sentNum inherited
      let mut omitSet : Std.HashSet String := {}
      -- I1 step 27: a postulate the record's idle step leaves out of this sentence is not required here
      for (p, anchor) in idleOmit.getD s.sentNum #[] do
        omitSet := omitSet.insert p
        grpIdle := grpIdle.push (p, anchor)
      for o in impOpt do runOptSet := runOptSet.insert o
      -- S23: Postulate 4 turning a Definition I.10 right angle into `∟` is allowed, never required (rule (b))
      for o in notationAllowedCites prevRaw s.rawText do runOptSet := runOptSet.insert o
      -- R657: a proposition Euclid's own sentence states as its reason is allowed, never required
      for o in statedReasonCites prevRaw s.rawText do runOptSet := runOptSet.insert o
      -- R658.5: a theorem Heath brackets at an earlier use in this proof is allowed, never required, when applied again
      for o in firstUseCites earlierRaw s.rawText do runOptSet := runOptSet.insert o
      prevRaw := s.rawText
      earlierRaw := earlierRaw.push s.rawText
      for ex in e05Exceptions do
        if ex.propNum == u.num && containsSub s.textNorm (Fidelity.norm ex.subNorm) then
          if let some om := ex.omitReq then omitSet := omitSet.insert om
          if let some al := ex.allowOpt then runOptSet := runOptSet.insert al
      let mut reqCites : Array String := #[]
      for hc in brackets ++ impReq ++ backRefs do
        if !omitSet.contains hc && !reqCites.contains hc then
          reqCites := reqCites.push hc
          runReqSet := runReqSet.insert hc
      sentReqs := sentReqs.push (s, reqCites)

    if let some (figPts, settingOutLines) := carryingSettingOutPts? then
      let p1Calls := linesPostulate1Calls lp.elabInfo grpCodeLines
      if !p1Calls.isEmpty && p1Calls.all (fun c => settingOutLines.contains c.line && c.bothGiven && figPts.contains c.pt1 && figPts.contains c.pt2) then
        runOptSet := runOptSet.insert "Postulate1"

    let mut leanAll : Array String := #[]
    let mut leanPropPost : Array String := #[]
    for full in linesConstNames lp.elabInfo grpCodeLines do
      if let some (cname, isPP) := canonCiteFromFull full u.num then
        if !leanAll.contains cname then leanAll := leanAll.push cname
        if isPP && !leanPropPost.contains cname then leanPropPost := leanPropPost.push cname
    -- e05sim: an inherited citation is cited beneath when a local `have` the Lean beneath uses cites it (`helperCites`)
    let viaHave : Array String := if grpInherited.isEmpty then #[] else
      helperCites lp.elabInfo lp.codeLines baseFileLine u.num grpCodeLines

    for (s, reqCites) in sentReqs do
      for hc in reqCites do
        if !leanAll.contains hc then
          if (grpInherited.getD s.sentNum #[]).contains hc && viaHave.contains hc then continue
          fs := fs.push {
            key := s!"missing:{citationSentenceAnchor s.textNorm}:{hc}"
            msg := s!"{lp.leanRel}:{s.fileLine}: '{clipStr s.rawText 120}' cites {hc}, missing in Lean beneath"
          }

    let anchorSent := grpSents.back!
    for lc in leanPropPost do
      if !runReqSet.contains lc && !runOptSet.contains lc then
        -- I1 step 27: the record says the call is left out here, and the Lean beneath still makes it
        if let some (_, anchor) := grpIdle.find? (·.1 == lc) then
          fs := fs.push {
            key := mkKey "idle_called" [anchor, lc]
            msg := s!"{lp.leanRel}:{anchorSent.fileLine}: the record's [[idle]] leaves {lc} out, and the Lean beneath '{clipStr anchorSent.rawText 120}' calls it"
          }
          continue
        fs := fs.push {
          key := s!"extra:{citationSentenceAnchor anchorSent.textNorm}:{lc}"
          msg := s!"{lp.leanRel}:{anchorSent.fileLine}: Lean beneath '{clipStr anchorSent.rawText 120}' cites {lc} not in Heath"
        }
  -- S5 review E05 F1: the code before the first Euclid sentence is beneath no sentence, so Heath cites nothing there:
  -- each proposition or postulate it cites is `extra`, anchored (as a group's extra is) at the sentence after it, the
  -- first; it meets no sentence's requirement.
  let first := sents[0]!
  for full in linesConstNames lp.elabInfo leadCode do
    if let some (lc, true) := canonCiteFromFull full u.num then
      let key := s!"extra:{citationSentenceAnchor first.textNorm}:{lc}"
      if !fs.any (·.key == key) then
        fs := fs.push {
          key
          msg := s!"{lp.leanRel}:{first.fileLine}: Lean before the first Euclid sentence '{clipStr first.rawText 120}' cites {lc} not in Heath"
        }
  return fs

/-- C1: the findings less the departures the unit's record lists (`[[route.citation_departures]]`), with the
    record's own departure errors; `emit` prints one `LISTED` line per discharged key (the edge's run). -/
def evalListedFindings (inp : CoreIn) (f : Facts) (u : BookIUnit) (emit : Bool := false) : IO (Array Finding) := do
  let raw ← evalFindings inp f u
  let recRel := s!"review/I/{pad2 u.num}.toml"
  let doc ← match ← readRecord inp recRel false with
    | .error err => return raw.push err
    | .ok d => pure d
  let result := applyCitationDepartures doc raw recRel
  if emit then
    for key in result.listed do IO.println s!"LISTED proof:{u.short} {key}"
  return result.findings

def core (inp : CoreIn) (f : Facts) (u : BookIUnit) : IO CoreOut := do
  let recRel := s!"review/I/{pad2 u.num}.toml"
  let mut fs ← evalListedFindings inp f u true
  match ← readRecord inp recRel true with
  | .ok _ => pure ()
  | .error err => if !fs.any (·.key == err.key) then fs := fs.push err
  return splitTimeouts fs

-- C1 (I1 re-cut): the causes C1's code may emit are named here too (`input_empty`, for no Euclid sentence, is an input
-- cause, implicit for every control: the lint refuses it declared). `read_rec` and `toml` remain reserved legacy causes;
-- `readRecord` now reports `input_*` causes, and `applyCitationDepartures` supplies `departure_*`.
private def e05Causes : Array String := #[
  "build", "env_audit", "read_lean", "meta", "missing_prop", "elab", "scan", "missing", "extra",
  "read_rec", "toml", "departure_malformed", "departure_reason_ruling", "departure_passage",
  "departure_duplicate", "departure_stale"
]

-- I1 step 27: the idle steps' causes, new (not legacy: their keys are in the grammar, `cause:h<hex>[:Name]`)
private def e05IdleCauses : Array String := #["idle_at", "idle_malformed", "idle_called"]

def control : Control := {
  id := "E05"
  family := "edition"
  scope := "unit"
  control := "Citations by sentence: under each Euclid sentence the Lean cites what Heath's brackets cite"
  redWhen := "a cited proposition missing beneath, or one Euclid does not cite there (code before the first sentence included), unless the unit's record lists that exact finding as a valid citation departure; a listed departure malformed, stale, repeated, naming a ruling or no one different passage; an idle step held by no one sentence, malformed, or called beneath"
  upstream := "E01"
  release := "v1"
  note := "Round 7 addendum: per-sentence bracket citation vs Lean citation check"
  edges := #[{
    id := "proof_citations"
    fromPats := #["text:u"]
    toPat := "proof:u"
    check := "proof_citations"
    status := .built
    order := 40
    note := "E05: Under each Euclid sentence in PropNN.lean, Lean cites Heath's bracket citations and no extra Prop/Postulate (none before the first sentence), but for the exact findings review/I/NN.toml lists as valid citation departures; a malformed or stale listing is red"
  }]
  routes := #[{
    check := "proof_citations"
    clean := "testdata/chain/clean"
    plant := "testdata/chain/bad-proof-citations"
    target := "proof:I.1"
    key := "missing:e0e9fe411ac1:Postulate1"
    keyPrefix := "missing:"
  }]
  inputs := #["Elements/BookI/PropNN.lean", "review/I/NN.toml"]
  causes := e05Causes ++ e05IdleCauses
  legacyCauses := e05Causes
}

end V1.Controls.E05

/-! ## Adapter -/

namespace V1.Controls.E05

open V1.Chain
open V1.Controls

def facts (ctx : ChainCtx) (_u : BookIUnit) : Facts := {
  timedOutMods := ctx.timedOutMods
  failedBuildMods := ctx.failedBuildMods
  builtModules := ctx.builtModules
  envAuditTimedOut := ctx.envAuditTimedOut
  envAuditErr? := ctx.envAuditErr?
  propMetaMap := ctx.propMetaMap
  propElabMap := ctx.propElabMap
}

def checks : Array (String × EdgeCheckFn) := #[
  ("proof_citations", leanUnitAdapter core facts)
]

end V1.Controls.E05

namespace V1.Chain

def evalProofCitations (ctx : ChainCtx) (u : BookIUnit) : IO (Array Finding) :=
  V1.Controls.E05.evalFindings (V1.Controls.CoreIn.ofCtx ctx) (V1.Controls.E05.facts ctx u) u

def checkProofCitations : EdgeCheckFn :=
  V1.Controls.leanUnitAdapter V1.Controls.E05.core V1.Controls.E05.facts

end V1.Chain
