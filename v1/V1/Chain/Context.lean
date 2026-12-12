import V1.Common
import V1.Prove
import V1.Agree
import V1.Reads
import V1.Chain.Types
import V1.Chain.Inputs
import V1.Controls.Core
import Verify.Model

namespace V1.Chain

-- `Postulate1Call`, `ConstRef`, `FVarBinder`, `FVarUse`, `PropElabInfo` moved to `V1/Chain/Types.lean` (same namespace).

structure CompanionCheckInfo where
  walked : Bool := false
  listedCount : Nat := 0
  errs : Array String := #[]
  deriving Inhabited

structure ExclusiveLemma where
  name : String
  module : String
  startLine : Nat
  endLine : Nat
  deriving Repr, BEq, Inhabited

structure ChainKernelState where
  outcomes : Std.HashMap String StepOutcome := {}
  deriving Inhabited

structure ChainCtx where
  tree : System.FilePath
  work : System.FilePath
  units : Array BookIUnit
  targets : ShippedTargets
  lockData? : Option LockData
  lockErr? : Option String
  frozenBinders? : Option FrozenBindersData := none
  frozenBindersErr? : Option String := none
  buildOk : Bool
  buildTimedOut : Bool := false
  foundationBuildOk : Bool
  foundationBuildTimedOut : Bool := false
  foundationBuildLog : String
  auditBuildOk : Bool
  auditBuildTimedOut : Bool := false
  failedBuildMods : Std.HashMap String String
  timedOutMods : Std.HashSet String := {}
  builtModules : Array String
  buildSorry : Bool
  buildLog : String
  releaseReport : ReleaseIReport
  releaseTimedOut : Bool := false
  releaseExitZero : Bool
  releaseGlobalErrs : Array String
  releaseUnitErrs : Std.HashMap String (Array String)
  factsOutcome : StepOutcome := .fail "unrun"
  freshFacts? : Option Base.Value
  freshByRef : Std.HashMap String Base.Value
  freshFactsDupRefs : Array String
  freshFactsBadEntries : Nat
  committedFacts? : Option Base.Value
  committedByRef : Std.HashMap String Base.Value
  committedFactsDupRefs : Array String
  committedFactsBadEntries : Nat
  committedFactsErr? : Option String
  factsGlobalDigest : String
  envAudit? : Option EnvAudit
  envAuditErr? : Option String
  envAuditTimedOut : Bool := false
  declaredAxiomMods : Std.HashMap String String
  sorryMods : Std.HashSet String
  sorryDeclMods : Array (String × String)
  nonUnitAuditReachedSorry : Bool
  entryBadAxioms : Std.HashMap String (Array String)
  entryWalked : Std.HashSet String
  bookIEntries : Array String := #[]
  frozenStmtBinders : Std.HashMap String String := {}
  entryStmtBinders : Std.HashMap String String := {}
  factsNameByRef : Std.HashMap String String := {}
  vocabMap : Std.HashMap String String
  envNames : Std.HashSet String
  theoremNames : Std.HashSet String := {}
  lemmaClosure : Std.HashMap String (Array String) := {}
  lemmaClosureForeign : Std.HashMap String (Array String) := {}
  deprecatedNames : Std.HashMap String String := {}
  propMetaMap : Std.HashMap Nat PropDeclMeta
  propElabMap : Std.HashMap Nat PropElabInfo
  existsDecls : Std.HashSet String
  defIIReached : Std.HashMap String (Array String)
  exclusiveLemmas : Std.HashMap String (Array ExclusiveLemma)
  companionsInfo : CompanionCheckInfo
  nameChecks : Array NameCheck
  nameGatherErrs : Array String
  kernelStateRef? : Option (IO.Ref (Option ChainKernelState)) := none
  kernelLake : String := "lake"
  kernelChecker : String := "leanchecker"
  kernelEnv : Array (String × Option String) := #[]
  kernelTimeoutMs? : Option Nat := none
  kernelStepTimeouts : StepTimeouts := {}
  linksErrs : Array String
  linksStructured : Array BookILinkFinding := #[]
  unitErrs : Array String
  overlapHeadingOk : Bool
  overlapRows : Array OverlapRow
  overlapParseErrs : Array OverlapParseError := #[]
  heathStore : HeathTextStore
  nodeFiles : Std.HashMap String (Array String)
  fileToNodes : Std.HashMap String (Array String)
  heathDir? : Option System.FilePath
  nodeDigests : Std.HashMap String (Array (String × String))
  /-- E1 (hole 7): the digests of the policy and evidence-packet nodes (digest only; compared by `--base`). -/
  inputDigests : Std.HashMap String (Array (String × String)) := {}
  /-- E1: what every core reads (`CoreIn.ofCtx`), built once by `buildChainCtx` with `CoreIn.load`'s producers. -/
  inputs : V1.Controls.CoreIn := default
  deriving Inhabited

private def escapeLeanStr (s : String) : String :=
  (s.replace "\\" "\\\\").replace "\"" "\\\""

private def mkChainProbeSource (modules : Array String) (queriesPath outPath : System.FilePath)
    (propNums elabPropNums : Array Nat) (entryPairs : Array (String × String))
    (frozenPairs : Array (String × String))
    (lockedAxioms vocabNames : Array String) : String :=
  let propListStr := "[" ++ String.intercalate ", " (propNums.toList.map toString) ++ "]"
  let elabListStr := "[" ++ String.intercalate ", " (elabPropNums.toList.map toString) ++ "]"
  let entryListStr := "[" ++ String.intercalate ", " (entryPairs.toList.map fun (r, n) => s!"(\"{escapeLeanStr r}\", \"{escapeLeanStr n}\")") ++ "]"
  let frozenListStr := "[" ++ String.intercalate ", " (frozenPairs.toList.map fun (r, n) => s!"(\"{escapeLeanStr r}\", \"{escapeLeanStr n}\")") ++ "]"
  let lockListStr := "[" ++ String.intercalate ", " (lockedAxioms.toList.map fun a => s!"\"{escapeLeanStr a}\"") ++ "]"
  let vocabListStr := "[" ++ String.intercalate ", " (vocabNames.toList.map fun v => s!"\"{escapeLeanStr v}\"") ++ "]"
  let imports := modules.toList.map fun m => s!"import {m}"
  String.intercalate "\n" ([
    "import Lean"
  ] ++ imports ++ [
    "open Lean in",
    "def v1Pad2 (n : Nat) : String := if n < 10 then \"0\" ++ toString n else toString n",
    "open Lean in",
    "def v1PrintOptions (o : Options) : Options :=",
    "  o |>.setBool `pp.notation false |>.setBool `pp.fullNames true",
    "    |>.setBool `pp.funBinderTypes true |>.setBool `pp.fieldNotation false",
    "    |>.setBool `pp.structureInstances false |>.set `format.width (100000 : Nat)",
    "open Lean in",
    "def v1OneLine (s : String) : String := Id.run do",
    "  let mut out := \"\"",
    "  let mut space := false",
    "  for c in s.toList do",
    "    if c.isWhitespace then space := true",
    "    else",
    "      if space && !out.isEmpty then out := out.push ' '",
    "      out := out.push c; space := false",
    "  return out",
    "open Lean in",
    "partial def v1StripForall : Expr → Expr",
    "  | .forallE _ _ b _ => v1StripForall b",
    "  | .mdata _ b => v1StripForall b",
    "  | e => e",
    "open Lean in",
    "def v1ReturnsExists (e : Expr) : Bool :=",
    "  (v1StripForall e).isAppOf ``Exists",
    "open Lean in",
    "def v1KindOf (env : Environment) (ci : ConstantInfo) : String :=",
    "  if Meta.isInstanceCore env ci.name then \"instance\" else",
    "  match ci with",
    "  | .defnInfo _ => \"def\"",
    "  | .thmInfo _ => \"theorem\"",
    "  | .opaqueInfo _ => \"opaque\"",
    "  | .inductInfo _ => if isStructure env ci.name then \"structure\" else \"inductive\"",
    "  | .ctorInfo _ => \"constructor\"",
    "  | .recInfo _ => \"recursor\"",
    "  | .axiomInfo _ => \"axiom\"",
    "  | .quotInfo _ => \"quotient\"",
    "open Lean in",
    "partial def v1UnwrapAliasConst (env : Environment) (c : Name) (depth : Nat := 0) : Array Name := Id.run do",
    "  if depth > 4 then return #[]",
    "  let some (.defnInfo dv) := env.find? c | return #[]",
    "  let mut body := dv.value",
    "  while true do",
    "    match body with",
    "    | .lam _ _ b _ => body := b",
    "    | .mdata _ b => body := b",
    "    | _ => break",
    "  let fn := body.getAppFn",
    "  match fn with",
    "  | .const target _ =>",
    "    if (`Elements).isPrefixOf target then",
    "      return #[target] ++ v1UnwrapAliasConst env target (depth + 1)",
    "    else return #[]",
    "  | _ => return #[]",
    "open Lean in",
    "def v1BookCallerLabel (mod : Name) : Option String := Id.run do",
    "  let ms := mod.toString",
    "  if ms.startsWith \"Elements.BookI.Prop\" then",
    "    let rest := String.ofList (ms.toList.drop 19)",
    "    if rest.length == 2 && rest.toList.all Char.isDigit then",
    "      if let some n := rest.toNat? then return some s!\"I.{n}\"",
    "  if (`Elements.BookII).isPrefixOf mod then return some \"II\"",
    "  if (`Elements.BookIII).isPrefixOf mod then return some \"III\"",
    "  return none",
    "open Lean in",
    "def v1NormBinderName (n : Name) : String :=",
    "  if n.isAnonymous || n.hasMacroScopes then \"_\" else n.toString",
    "open Lean in",
    "partial def v1BinderSig : Expr → String",
    "  | .forallE n d b bi =>",
    "    let biTag := match bi with",
    "      | .default => \"()\" | .implicit => \"{}\" | .strictImplicit => \"⦃⦄\" | .instImplicit => \"[]\"",
    "    s!\"∀[{biTag}:{v1NormBinderName n}]({v1BinderSig d})({v1BinderSig b})\"",
    "  | .lam n d b bi =>",
    "    let biTag := match bi with",
    "      | .default => \"()\" | .implicit => \"{}\" | .strictImplicit => \"⦃⦄\" | .instImplicit => \"[]\"",
    "    s!\"λ[{biTag}:{v1NormBinderName n}]({v1BinderSig d})({v1BinderSig b})\"",
    "  | .letE n t v b _ =>",
    "    s!\"let[{v1NormBinderName n}]({v1BinderSig t})({v1BinderSig v})({v1BinderSig b})\"",
    "  | .app f a =>",
    "    let sf := v1BinderSig f",
    "    let sa := v1BinderSig a",
    "    if sf.isEmpty then sa else if sa.isEmpty then sf else s!\"({sf} {sa})\"",
    "  | .mdata _ e => v1BinderSig e",
    "  | .proj _ _ e => v1BinderSig e",
    "  | _ => \"\"",
    "open Lean in",
    "partial def v1CollectMVars (e : Expr) (acc : Array MVarId := #[]) : Array MVarId :=",
    "  match e with",
    "  | .mvar m => if acc.contains m then acc else acc.push m",
    "  | .app f a => v1CollectMVars a (v1CollectMVars f acc)",
    "  | .lam _ d b _ => v1CollectMVars b (v1CollectMVars d acc)",
    "  | .forallE _ d b _ => v1CollectMVars b (v1CollectMVars d acc)",
    "  | .letE _ t v b _ => v1CollectMVars b (v1CollectMVars v (v1CollectMVars t acc))",
    "  | .mdata _ b => v1CollectMVars b acc",
    "  | .proj _ _ b => v1CollectMVars b acc",
    "  | _ => acc",
    "open Lean in",
    "def v1ResolveGivenFVarName (mctx? : Option MetavarContext) (givenFVars : Std.HashMap FVarId String) (e : Expr) : Option String := Id.run do",
    "  let mut cur := e",
    "  for _ in [:8] do",
    "    match cur with",
    "    | .mdata _ inner => cur := inner",
    "    | .fvar fid => return givenFVars[fid]?",
    "    | .mvar mid =>",
    "      match mctx?.bind (·.getExprAssignmentCore? mid) with",
    "      | some nxt => cur := nxt",
    "      | none => return none",
    "    | _ => return none",
    "  return none",
    "open Lean in",
    "partial def v1CollectPostulate1Calls (mctx? : Option MetavarContext) (givenFVars : Std.HashMap FVarId String) : Expr → Array (Bool × String × String)",
    "  | e@(.app _ _) =>",
    "    let fn := e.getAppFn",
    "    let args := e.getAppArgs",
    "    let rest := args.foldl (fun acc a => acc ++ v1CollectPostulate1Calls mctx? givenFVars a) #[]",
    "    match fn with",
    "    | .const c _ =>",
    "      if c == `Elements.Postulate1 then",
    "        let entry := if args.size >= 2 then",
    "            match v1ResolveGivenFVarName mctx? givenFVars args[0]!, v1ResolveGivenFVarName mctx? givenFVars args[1]! with",
    "            | some p1, some p2 => (true, p1, p2)",
    "            | _, _ => (false, \"\", \"\")",
    "          else (false, \"\", \"\")",
    "        #[entry] ++ rest",
    "      else v1CollectPostulate1Calls mctx? givenFVars fn ++ rest",
    "    | _ => v1CollectPostulate1Calls mctx? givenFVars fn ++ rest",
    "  | .const c _ => if c == `Elements.Postulate1 then #[(false, \"\", \"\")] else #[]",
    "  | .lam _ d b _ => v1CollectPostulate1Calls mctx? givenFVars d ++ v1CollectPostulate1Calls mctx? givenFVars b",
    "  | .forallE _ d b _ => v1CollectPostulate1Calls mctx? givenFVars d ++ v1CollectPostulate1Calls mctx? givenFVars b",
    "  | .letE _ t v b _ => v1CollectPostulate1Calls mctx? givenFVars t ++ v1CollectPostulate1Calls mctx? givenFVars v ++ v1CollectPostulate1Calls mctx? givenFVars b",
    "  | .mdata _ b => v1CollectPostulate1Calls mctx? givenFVars b",
    "  | .proj _ _ b => v1CollectPostulate1Calls mctx? givenFVars b",
    "  | _ => #[]",
    "open Lean in",
    "def v1IsBookMainEntry (n : Name) : Bool := Id.run do",
    "  match n.toString.splitOn \".\" with",
    "  | [\"Elements\", bk, propSeg] =>",
    "    if (bk == \"BookI\" || bk == \"BookII\" || bk == \"BookIII\") && propSeg.startsWith \"Prop\" then",
    "      let rest := String.ofList (propSeg.toList.drop 4)",
    "      return !rest.isEmpty && rest.toList.all Char.isDigit",
    "    else return false",
    "  | [\"Elements\", bk, propSeg, \"porism\"] =>",
    "    if (bk == \"BookI\" || bk == \"BookII\" || bk == \"BookIII\") && propSeg.startsWith \"Prop\" then",
    "      let rest := String.ofList (propSeg.toList.drop 4)",
    "      return !rest.isEmpty && rest.toList.all Char.isDigit",
    "    else return false",
    "  | _ => return false",
    "open Lean in",
    "def v1IsCompilerAuxDecl (env : Environment) (n : Name) : Bool :=",
    "  isAuxRecursor env n || isNoConfusion env n || Meta.isMatcherCore env n ||",
    "  env.isProjectionFn n || isStructure env n",
    -- T34 round 2 (I.45): a name component Lean generates for a declaration it derives from a source declaration:
    -- Lean 4.35's reserved names (`Meta/Eqns`, `Match/MatchEqs`, `CongrTheorems`, `FunInd`, `Injective`, ...), and
    -- any internal component (`_proof_1_12`, `_auxLemma`, `_unary`, ...). (Review round 2: `_`-prefixed and numeric
    -- components were missing, so I.45 still failed closed on CS3.)
    "def v1IsGeneratedSuffix (s : String) : Bool := Id.run do",
    "  if s.startsWith \"_\" then return true",
    "  if [\"eq_def\", \"eq_unfold\", \"splitter\", \"congr_simp\", \"induct\", \"induct_unfolding\", \"mutual_induct\",",
    "      \"mutual_induct_unfolding\", \"fun_cases\", \"fun_cases_unfolding\", \"fixpoint_induct\", \"coinduct\",",
    "      \"strong_coinduct\", \"partial_correctness\", \"mutual_partial_correctness\", \"else_eq\", \"inj\", \"injEq\",",
    "      \"hinj\"].contains s then return true",
    "  for p in [\"eq_\", \"congr_eq_\", \"hcongr_\", \"match_\", \"proof_\"] do",
    "    let rest := s.toList.drop p.length",
    "    if s.startsWith p && !rest.isEmpty && rest.all Char.isDigit then return true",
    "  return false",
    -- Strip generated components until a declaration owned inside the unit's imports is found; that declaration.
    "open Lean in",
    "partial def v1InsideSource (env : Environment) (inside : NameSet) (n : Name) : Option Name :=",
    "  let parent? : Option Name := match n with",
    "    | .str p s => if v1IsGeneratedSuffix s then some p else none",
    "    | .num p _ => some p",
    "    | _ => none",
    "  match parent? with",
    "  | none => none",
    "  | some p =>",
    "    if (env.getModuleIdxFor? p).any (fun i => inside.contains env.header.moduleNames[i.toNat]!) then some p",
    "    else v1InsideSource env inside p",
    -- A constant owned outside the unit's imports is a copy Lean realized there (an equation lemma, a matcher's
    -- private lemma or splitter, ...): its source declaration, owned inside the imports, if there is one.
    "open Lean in",
    "def v1SourceDecl (env : Environment) (inside : NameSet) (c : Name) : Option Name :=",
    "  let u := if isPrivateName c then privateToUserName c else c",
    "  if u != c && (env.getModuleIdxFor? u).any (fun i => inside.contains env.header.moduleNames[i.toNat]!) then some u",
    "  else v1InsideSource env inside u",
    "open Lean in",
    "def v1PosLe (a b : Position) : Bool :=",
    "  a.line < b.line || (a.line == b.line && a.column ≤ b.column)",
    "open Lean in",
    "partial def v1ForallParamNames : Expr → Array String",
    "  | .forallE n _ b _ => #[v1NormBinderName n] ++ v1ForallParamNames b",
    "  | .mdata _ e => v1ForallParamNames e",
    "  | _ => #[]",
    "open Lean in",
    "structure V1ElabAcc where",
    "  cRefs : Std.HashSet String := {}",
    "  cRefArr : Array Json := #[]",
    "  termBinderFids : Std.HashSet String := {}",
    "  tacBinders : Std.HashMap String (String × Nat × Nat × Nat) := {}",
    "  bSeen : Std.HashSet String := {}",
    "  bArr : Array Json := #[]",
    "  uSeen : Std.HashSet String := {}",
    "  uArr : Array Json := #[]",
    "  p1Arr : Array Json := #[]",
    "open Lean in",
    "def v1PushCRef (ln : Nat) (nm : String) (st : V1ElabAcc) : V1ElabAcc :=",
    "  let k := toString ln ++ \":\" ++ nm",
    "  if st.cRefs.contains k then st",
    "  else { st with cRefs := st.cRefs.insert k, cRefArr := st.cRefArr.push (Json.arr #[Json.num ln, Json.str nm]) }",
    "open Lean in",
    "def v1PushBinder (fid un : String) (ln col : Nat) (st : V1ElabAcc) : V1ElabAcc :=",
    "  let k := fid ++ \":\" ++ un ++ \":\" ++ toString ln ++ \":\" ++ toString col",
    "  if st.bSeen.contains k then st",
    "  else { st with bSeen := st.bSeen.insert k, bArr := st.bArr.push (Json.arr #[Json.str fid, Json.str un, Json.num ln, Json.num col]) }",
    "open Lean in",
    "def v1PushUse (fid : String) (ln col : Nat) (st : V1ElabAcc) : V1ElabAcc :=",
    "  let k := fid ++ \":\" ++ toString ln ++ \":\" ++ toString col",
    "  if st.uSeen.contains k then st",
    "  else { st with uSeen := st.uSeen.insert k, uArr := st.uArr.push (Json.arr #[Json.str fid, Json.num ln, Json.num col]) }",
    "open Lean in",
    "partial def v1FindFirstKind (k : Name) (stx : Syntax) : Option Syntax := Id.run do",
    "  if stx.getKind == k then return some stx",
    "  for arg in stx.getArgs do",
    "    if let some hit := v1FindFirstKind k arg then return some hit",
    "  return none",
    "open Lean in",
    "partial def v1FindAllKind (k : Name) (stx : Syntax) (acc : Array Syntax := #[]) : Array Syntax := Id.run do",
    "  let mut out := if stx.getKind == k then acc.push stx else acc",
    "  for arg in stx.getArgs do",
    "    out := v1FindAllKind k arg out",
    "  return out",
    "open Lean in",
    "def v1FindPropDeclStx (trees : PersistentArray Elab.InfoTree) (fileMap : FileMap) (propShortName : String) (propStartLine propEndLine : Nat) : Option (Elab.InfoTree × Syntax) := Id.run do",
    "  for tree in trees do",
    "    let hit := tree.foldInfo (init := (none : Option Syntax)) fun _ctx info acc =>",
    "      match acc with",
    "      | some _ => acc",
    "      | none =>",
    "        match info with",
    "        | .ofCommandInfo ci =>",
    "          if ci.stx.getKind == ``Lean.Parser.Command.declaration then",
    "            let pLo := ((ci.stx.getPos? true).map (fun p => (fileMap.toPosition p).line)).getD 0",
    "            let pHi := ((ci.stx.getTailPos? true).map (fun p => (fileMap.toPosition p).line)).getD 0",
    "            if pLo <= propEndLine && propStartLine <= pHi then",
    "              match v1FindFirstKind ``Lean.Parser.Command.declId ci.stx with",
    "              | some did =>",
    "                let idNm := did[0].getId",
    "                if idNm.toString == propShortName || idNm.toString.endsWith (\".\" ++ propShortName) then some ci.stx else none",
    "              | none => none",
    "            else none",
    "          else none",
    "        | _ => none",
    "    if let some stx := hit then return some (tree, stx)",
    "  return none",
    "open Lean in",
    "def v1CollectTreeBinders (tree : Elab.InfoTree) (pred : Nat → Bool) : Array (Nat × FVarId × String) := Id.run do",
    "  return tree.foldInfo (init := #[]) fun _ctx info acc =>",
    "    match info with",
    "    | .ofTermInfo ti =>",
    "      if ti.isBinder then",
    "        if let .fvar fid := ti.expr then",
    "          if let some p := ti.stx.getPos? true then",
    "            let bIdx := p.byteIdx",
    "            if pred bIdx then",
    "              match ti.lctx.find? fid with",
    "              | some ld =>",
    "                if !ld.isLet && !ld.isAuxDecl && !ld.isImplementationDetail && !ld.userName.hasMacroScopes then",
    "                  acc.push (bIdx, fid, ld.userName.toString)",
    "                else acc",
    "              | none => acc",
    "            else acc",
    "          else acc",
    "        else acc",
    "      else acc",
    "    | _ => acc",
    "open Lean in",
    "def v1CollectSpanBinders (trees : PersistentArray Elab.InfoTree) (lo hi : Nat) : Array (Nat × FVarId × String) := Id.run do",
    "  let mut out : Array (Nat × FVarId × String) := #[]",
    "  for tree in trees do",
    "    out := out ++ v1CollectTreeBinders tree (fun bIdx => lo <= bIdx && bIdx < hi)",
    "  return out",
    "open Lean in",
    "partial def v1TopParamName? (topNames : Array String) (extraDepth : Nat) : Expr → Option String",
    "  | .bvar k =>",
    "    if k >= extraDepth then",
    "      let up := k - extraDepth",
    "      if up < topNames.size then some topNames[topNames.size - 1 - up]! else none",
    "    else none",
    "  | .mdata _ e => v1TopParamName? topNames extraDepth e",
    "  | _ => none",
    "open Lean in",
    "partial def v1WalkWhereForwarded (pre : String) (topNames : Array String) (extraDepth : Nat) (e : Expr)",
    "    (st : Std.HashMap Name (Option (Array (Option String)))) : Std.HashMap Name (Option (Array (Option String))) :=",
    "  match e with",
    "  | .app _ _ =>",
    "    let fn := e.getAppFn",
    "    let args := e.getAppArgs",
    "    let st1 := match fn with",
    "      | .const c _ =>",
    "        if c.toString.startsWith pre then",
    "          let here := args.map (v1TopParamName? topNames extraDepth)",
    "          let nextVal : Option (Array (Option String)) := match st[c]? with",
    "            | none => if here.isEmpty then none else some here",
    "            | some none => none",
    "            | some (some prev) =>",
    "              if prev.size != here.size then none",
    "              else some (Array.ofFn fun (i : Fin prev.size) =>",
    "                match prev[i], here[i.val]! with",
    "                | some a, some b => if a == b then some a else none",
    "                | _, _ => none)",
    "          st.insert c nextVal",
    "        else st",
    "      | _ => v1WalkWhereForwarded pre topNames extraDepth fn st",
    "    args.foldl (fun acc a => v1WalkWhereForwarded pre topNames extraDepth a acc) st1",
    "  | .lam _ d b _ => v1WalkWhereForwarded pre topNames (extraDepth + 1) b (v1WalkWhereForwarded pre topNames extraDepth d st)",
    "  | .forallE _ d b _ => v1WalkWhereForwarded pre topNames (extraDepth + 1) b (v1WalkWhereForwarded pre topNames extraDepth d st)",
    "  | .letE _ t v b _ => v1WalkWhereForwarded pre topNames (extraDepth + 1) b (v1WalkWhereForwarded pre topNames extraDepth v (v1WalkWhereForwarded pre topNames extraDepth t st))",
    "  | .mdata _ inner => v1WalkWhereForwarded pre topNames extraDepth inner st",
    "  | .proj _ _ inner => v1WalkWhereForwarded pre topNames extraDepth inner st",
    "  | _ => st",
    "open Lean in",
    "def v1WhereForwardedDecls (fileEnv : Environment) (propFullName : Name) (headerParamCount : Nat) : Std.HashMap Name (Array (Option String)) := Id.run do",
    "  let some ci := fileEnv.find? propFullName | return {}",
    "  let some val := ci.value? (allowOpaque := true) | return {}",
    "  let mut body := val",
    "  let mut topNames : Array String := #[]",
    "  let mut peeled := 0",
    "  while peeled < headerParamCount do",
    "    match body with",
    "    | .lam n _ b _ =>",
    "      topNames := topNames.push (v1NormBinderName n)",
    "      body := b",
    "      peeled := peeled + 1",
    "    | _ => break",
    "  let res := v1WalkWhereForwarded (propFullName.toString ++ \".\") topNames 0 body {}",
    "  let mut out : Std.HashMap Name (Array (Option String)) := {}",
    "  for (nm, optArr) in res.toList do",
    "    if let some arr := optArr then",
    "      out := out.insert nm arr",
    "  return out",
    "open Lean in",
    "partial def v1WalkInfoTree (fileEnv : Environment) (fileMap : FileMap) (givenFVars : Std.HashMap FVarId String)",
    "    (enclosingLine : Nat) (inTactic : Bool) (tree : Elab.InfoTree) (st : V1ElabAcc) :",
    "    V1ElabAcc × Std.HashSet MVarId × Bool :=",
    "  match tree with",
    "  | .context _ t => v1WalkInfoTree fileEnv fileMap givenFVars enclosingLine inTactic t st",
    "  | .hole _ => (st, {}, false)",
    "  | .node info children => Id.run do",
    "    let stx := info.stx",
    "    let pos? := (stx.getPos? true).orElse (fun _ => stx.getPos? false)",
    "    let tailPos? := (stx.getTailPos? true).orElse (fun _ => stx.getTailPos? false)",
    "    let startPos := pos?.map fileMap.toPosition",
    "    let endPos := tailPos?.map fileMap.toPosition",
    "    let rawLn := (startPos.map (·.line)).getD 0",
    "    let ln := if rawLn > 0 then rawLn else enclosingLine",
    "    let endLn := (endPos.map (·.line)).getD ln",
    "    let col := (startPos.map (·.column)).getD 0",
    "    let isTacNode := match info with | .ofTacticInfo _ => true | _ => false",
    "    let childInTac := inTactic || isTacNode",
    "    let mut curSt := st",
    "    let mut childAccounted : Std.HashSet MVarId := {}",
    "    let mut hasChildTactic := false",
    "    for ch in children.toArray do",
    "      let (nextSt, chAcc, chHasTac) := v1WalkInfoTree fileEnv fileMap givenFVars ln childInTac ch curSt",
    "      curSt := nextSt",
    "      for m in chAcc.toArray do childAccounted := childAccounted.insert m",
    "      if chHasTac then hasChildTactic := true",
    "    let recordElemConst := fun (lineNo : Nat) (cname : Name) (acc : V1ElabAcc) => Id.run do",
    "      let mut a := acc",
    "      if (`Elements).isPrefixOf cname then",
    "        a := v1PushCRef lineNo cname.toString a",
    "      for aliasTarget in v1UnwrapAliasConst fileEnv cname do",
    "        a := v1PushCRef lineNo aliasTarget.toString a",
    "      return a",
    "    match info with",
    "    | .ofTermInfo ti =>",
    "      if ti.isBinder then",
    "        if let .fvar fid := ti.expr then",
    "          curSt := { curSt with termBinderFids := curSt.termBinderFids.insert fid.name.toString }",
    "          let un := (ti.lctx.find? fid).map (·.userName.toString) |>.getD \"\"",
    "          if !un.isEmpty then",
    "            curSt := v1PushBinder fid.name.toString un ln col curSt",
    "      else",
    "        match ti.expr with",
    "        | .const cname _ =>",
    "          curSt := recordElemConst ln cname curSt",
    "        | .fvar fid =>",
    "          curSt := v1PushUse fid.name.toString ln col curSt",
    "        | _ =>",
    "          if ti.stx.getKind == ``Lean.Parser.Term.anonymousCtor then",
    "            if let some cname := ti.expectedType?.bind (·.getAppFn.constName?) then",
    "              if (`Elements).isPrefixOf cname then",
    "                curSt := v1PushCRef ln cname.toString curSt",
    "        if !hasChildTactic && (ln == endLn || children.isEmpty) then",
    "          for cname in ti.expr.getUsedConstants do",
    "            curSt := recordElemConst ln cname curSt",
    "        if !inTactic && !hasChildTactic && ti.expr.isApp then",
    "          if ti.expr.getAppFn.constName? == some `Elements.Postulate1 then",
    "            for (isG, p1, p2) in v1CollectPostulate1Calls none givenFVars ti.expr do",
    "              curSt := { curSt with p1Arr := curSt.p1Arr.push (Json.arr #[Json.num ln, Json.bool isG, Json.str p1, Json.str p2]) }",
    "      return (curSt, childAccounted, hasChildTactic)",
    "    | .ofFieldInfo fi =>",
    "      if (`Elements).isPrefixOf fi.projName then",
    "        curSt := v1PushCRef ln fi.projName.toString curSt",
    "      return (curSt, childAccounted, hasChildTactic)",
    "    | .ofTacticInfo tci =>",
    "      let stxSpan := match tci.stx.getPos? true, tci.stx.getTailPos? true with",
    "        | some a, some b => b.byteIdx - a.byteIdx",
    "        | _, _ => 1000000000",
    "      let mut beforeFVs : Std.HashSet FVarId := {}",
    "      let mut tb' := curSt.tacBinders",
    "      for g in tci.goalsBefore do",
    "        if let some decl := tci.mctxBefore.findDecl? g then",
    "          beforeFVs := decl.lctx.foldl (init := beforeFVs) fun acc ld => acc.insert ld.fvarId",
    "          if let some e := tci.mctxAfter.getExprAssignmentCore? g then",
    "            for fv in (Lean.collectFVars {} e).fvarIds do",
    "              if decl.lctx.contains fv then",
    "                curSt := v1PushUse fv.name.toString ln col curSt",
    "      for gA in tci.goalsAfter do",
    "        if let some decl := tci.mctxAfter.findDecl? gA then",
    "          tb' := decl.lctx.foldl (init := tb') fun acc ld =>",
    "            if !ld.isAuxDecl && !ld.isImplementationDetail && !beforeFVs.contains ld.fvarId then",
    "              let fid := ld.fvarId.name.toString",
    "              let un := ld.userName.toString",
    "              if un.isEmpty then acc",
    "              else match acc[fid]? with",
    "                | some (_, _, _, prevSpan) => if stxSpan < prevSpan then acc.insert fid (un, ln, col, stxSpan) else acc",
    "                | none => acc.insert fid (un, ln, col, stxSpan)",
    "            else acc",
    "      curSt := { curSt with tacBinders := tb' }",
    "      let mut myAccounted := childAccounted",
    "      let mut visitedM : Std.HashSet MVarId := {}",
    "      let mut todoM : Array MVarId := tci.goalsBefore.toArray",
    "      while h : todoM.size > 0 do",
    "        let m := todoM.back",
    "        todoM := todoM.pop",
    "        if visitedM.contains m then continue",
    "        visitedM := visitedM.insert m",
    "        if (tci.mctxBefore.getExprAssignmentCore? m).isSome then continue",
    "        if let some e := tci.mctxAfter.getExprAssignmentCore? m then",
    "          if !childAccounted.contains m then",
    "            myAccounted := myAccounted.insert m",
    "            for cname in e.getUsedConstants do",
    "              curSt := recordElemConst ln cname curSt",
    "            for (isG, p1, p2) in v1CollectPostulate1Calls (some tci.mctxAfter) givenFVars e do",
    "              curSt := { curSt with p1Arr := curSt.p1Arr.push (Json.arr #[Json.num ln, Json.bool isG, Json.str p1, Json.str p2]) }",
    "          for subM in v1CollectMVars e do",
    "            if !visitedM.contains subM then todoM := todoM.push subM",
    "        else if let some d := tci.mctxAfter.getDelayedMVarAssignmentCore? m then",
    "          if (tci.mctxBefore.getDelayedMVarAssignmentCore? m).isNone then",
    "            if !childAccounted.contains m then myAccounted := myAccounted.insert m",
    "            if !visitedM.contains d.mvarIdPending then todoM := todoM.push d.mvarIdPending",
    "      return (curSt, myAccounted, true)",
    "    | _ => return (curSt, childAccounted, hasChildTactic)",
    "open Lean in",
    "unsafe def v1RunProbe : Elab.Command.CommandElabM Unit := do",
    "  let env ← getEnv",
    "  let lib ← IO.FS.realPath (← getLibDir (← getBuildDir))",
    "  let mut toolchain : NameSet := {}",
    "  for mod in env.header.moduleNames do",
    "    unless [`Init, `Std, `Lean, `Lake].any (·.isPrefixOf mod) do continue",
    "    let file ← IO.FS.realPath (← findOLean mod)",
    "    if lib.components.isPrefixOf file.components then",
    "      toolchain := toolchain.insert mod",
    s!"  let propNumsList : List Nat := {propListStr}",
    "  let mut compWalked : Bool := false",
    "  let mut compCount : Nat := 0",
    "  let mut compErrs : Array String := #[]",
    "  let mut compList : List (Name × String) := []",
    "  let mut compNameSet : NameSet := {}",
    "  if env.contains `Elements.companions then",
    "    compWalked := true",
    "    let compExpr ← Elab.Command.liftTermElabM do",
    "      let val ← unsafe Meta.evalExpr (List (Name × String)) (mkApp (mkConst ``List [Level.zero]) (mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Name) (mkConst ``String))) (mkConst `Elements.companions)",
    "      pure val",
    "    compList := compExpr",
    "    compCount := compExpr.length",
    "    for (c, _r) in compExpr do",
    "      compNameSet := compNameSet.insert c",
    "      if !env.contains c then",
    "        compErrs := compErrs.push s!\"companion {c} is not declared\"",
    "      else match c with",
    "        | .str p s =>",
    "          if s == \"porism\" then",
    "            compErrs := compErrs.push s!\"companion {c}: porism is not a companion\"",
    "          else if !env.contains p then",
    "            compErrs := compErrs.push s!\"companion {c}: parent {p} is not declared\"",
    "          else",
    "            let pStr := p.toString",
    "            if !(pStr.startsWith \"Elements.BookI.Prop\" || pStr.startsWith \"Elements.BookII.Prop\" || pStr.startsWith \"Elements.BookIII.Prop\") then",
    "              compErrs := compErrs.push s!\"companion {c}: not in a proposition namespace\"",
    "        | _ => compErrs := compErrs.push s!\"companion {c}: not in a proposition namespace\"",
    "  let mut bookIEntries : Array String := #[]",
    "  for pn in propNumsList do",
    "    let pNm := Name.mkStr3 \"Elements\" \"BookI\" s!\"Prop{pn}\"",
    "    if env.contains pNm then bookIEntries := bookIEntries.push s!\"I.{pn}\"",
    "    let porNm := Name.str pNm \"porism\"",
    "    if env.contains porNm then bookIEntries := bookIEntries.push s!\"I.{pn} Por.\"",
    "  for (c, r) in compList do",
    "    if (`Elements.BookI).isPrefixOf c && !bookIEntries.contains r then",
    "      bookIEntries := bookIEntries.push r",
    "  let mut unitPropModSet : Std.HashSet String := {}",
    "  for pn in propNumsList do",
    "    unitPropModSet := unitPropModSet.insert s!\"Elements.BookI.Prop{v1Pad2 pn}\"",
    "  let isAuditMod := fun (m : Name) => m == `Audit || (`Audit).isPrefixOf m",
    "  let mut declaredAxNames : NameSet := {}",
    "  let mut declaredAxioms : Array (String × String) := #[]",
    "  let mut declaredAxMods : Array (String × String) := #[]",
    "  let mut directSorry : Array String := #[]",
    "  let mut directSorrySeen : NameSet := {}",
    "  let mut sorryMods : Std.HashSet String := {}",
    "  let mut sorryDeclMods : Array (String × String) := #[]",
    "  let mut sorryDeclModSeen : Std.HashSet String := {}",
    "  let mut todo : Array Name := #[]",
    "  let mut todoNonUnit : Array Name := #[]",
    "  let mut existsDecls : Array String := #[]",
    "  let mut theoremNames : Array String := #[]",
    "  let mut defIIConsts : NameSet := {}",
    "  let mut revUsers : Std.HashMap Name (Array Name) := {}",
    "  let mut candidateExLemmas : Array (Name × Name) := #[]",
    "  let mut inductRangesByMod : Std.HashMap Name (Array (Position × Position)) := {}",
    "  let mut trustedFoundations : NameSet := {}",
    s!"  for tn in ({lockListStr} : List String) ++ ({vocabListStr} : List String) do",
    "    let nm1 := ((\"Elements.\" ++ tn).splitOn \".\").foldl Name.str Name.anonymous",
    "    let nm2 := (tn.splitOn \".\").foldl Name.str Name.anonymous",
    "    -- Use the same resolution as the lock/vocabulary audit, not both possible spellings.",
    "    if env.contains nm1 then trustedFoundations := trustedFoundations.insert nm1",
    "    else if env.contains nm2 then trustedFoundations := trustedFoundations.insert nm2",
    "  for i in [:env.header.moduleNames.size] do",
    "    let mod := env.header.moduleNames[i]!",
    "    let modStr := mod.toString",
    "    let isTc := toolchain.contains mod",
    "    if isTc then continue",
    "    let inNonUnit := !unitPropModSet.contains modStr && !isAuditMod mod",
    "    if h : i < env.header.moduleData.size then",
    "      for n in env.header.moduleData[i].constNames do",
    "        if mod == `Elements.Foundations.DefinitionsII then",
    "          defIIConsts := defIIConsts.insert n",
    "        let some ci := env.find? n | continue",
    "        todo := todo.push n",
    "        if inNonUnit then todoNonUnit := todoNonUnit.push n",
    "        let disp := if isPrivateName n then (privateToUserName n).toString else n.toString",
    "        if (`Elements).isPrefixOf mod then",
    "          let s := n.toString",
    "          if ci.isTheorem then theoremNames := theoremNames.push s",
    "          if !n.isInternal && v1ReturnsExists ci.type then",
    "            existsDecls := existsDecls.push s",
    "        let usedTy := ci.type.getUsedConstants",
    "        let usedVal := match ci.value? (allowOpaque := true) with",
    "          | some v => v.getUsedConstants",
    "          | none => #[]",
    "        for dep in usedTy do",
    "          revUsers := revUsers.insert dep ((revUsers.getD dep #[]).push n)",
    "        for dep in usedVal do",
    "          revUsers := revUsers.insert dep ((revUsers.getD dep #[]).push n)",
    "        if let .inductInfo _ := ci then",
    "          if let some idr ← findDeclarationRanges? n then",
    "            inductRangesByMod := inductRangesByMod.insert mod ((inductRangesByMod.getD mod #[]).push (idr.range.pos, idr.range.endPos))",
    "        if !trustedFoundations.contains n && !v1IsCompilerAuxDecl env n && !v1IsBookMainEntry n && !compNameSet.contains n then",
    "          match ci with",
    "          | .thmInfo _ => candidateExLemmas := candidateExLemmas.push (n, mod)",
    "          | .defnInfo _ => candidateExLemmas := candidateExLemmas.push (n, mod)",
    "          | .opaqueInfo _ => candidateExLemmas := candidateExLemmas.push (n, mod)",
    "          | _ => pure ()",
    "        if usedTy.contains ``sorryAx || usedVal.contains ``sorryAx then",
    "          sorryMods := sorryMods.insert modStr",
    "          if !directSorrySeen.contains n then",
    "            directSorrySeen := directSorrySeen.insert n",
    "            directSorry := directSorry.push disp",
    "          let dmKey := disp ++ \"@\" ++ modStr",
    "          if !sorryDeclModSeen.contains dmKey then",
    "            sorryDeclModSeen := sorryDeclModSeen.insert dmKey",
    "            sorryDeclMods := sorryDeclMods.push (disp, modStr)",
    "        if ci.isAxiom then",
    "          declaredAxNames := declaredAxNames.insert n",
    "          let s := n.toString",
    "          let axKey := if (`Elements).isPrefixOf mod && s.startsWith \"Elements.\" then",
    "              String.ofList (s.toList.drop 9)",
    "            else s",
    "          let tyStr ← Elab.Command.liftTermElabM <| withOptions v1PrintOptions do",
    "            return v1OneLine ((← Meta.ppExpr ci.type).pretty 100000)",
    "          declaredAxioms := declaredAxioms.push (axKey, tyStr)",
    "          declaredAxMods := declaredAxMods.push (axKey, modStr)",
    "  let leanFound : List Name := [``propext, ``Classical.choice, ``Quot.sound]",
    "  let mut visited : NameSet := {}",
    "  let mut reachedSorry := false",
    "  while h : todo.size > 0 do",
    "    let c := todo.back",
    "    todo := todo.pop",
    "    if visited.contains c then continue",
    "    visited := visited.insert c",
    "    if c == ``sorryAx then",
    "      reachedSorry := true",
    "      continue",
    "    let some ci := env.find? c | continue",
    "    if let some idx := env.getModuleIdxFor? c then",
    "      if toolchain.contains env.header.moduleNames[idx.toNat]! then continue",
    "    todo := todo ++ ci.type.getUsedConstants",
    "    match ci with",
    "    | .defnInfo v => todo := todo ++ v.value.getUsedConstants",
    "    | .thmInfo v => todo := todo ++ v.value.getUsedConstants",
    "    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants",
    "    | .inductInfo v => todo := todo ++ v.ctors.toArray",
    "    | .ctorInfo v => todo := todo ++ #[v.induct]",
    "    | _ => pure ()",
    "  let mut visitedNU : NameSet := {}",
    "  let mut nonUnitReachedSorry := false",
    "  let mut extraReached : Array String := #[]",
    "  let mut extraSeen : NameSet := {}",
    "  while h : todoNonUnit.size > 0 do",
    "    let c := todoNonUnit.back",
    "    todoNonUnit := todoNonUnit.pop",
    "    if visitedNU.contains c then continue",
    "    visitedNU := visitedNU.insert c",
    "    if c == ``sorryAx then",
    "      nonUnitReachedSorry := true",
    "      continue",
    "    let some ci := env.find? c | continue",
    "    if let some idx := env.getModuleIdxFor? c then",
    "      if toolchain.contains env.header.moduleNames[idx.toNat]! then",
    "        if ci.isAxiom && !leanFound.contains c && !declaredAxNames.contains c && !extraSeen.contains c then",
    "          extraSeen := extraSeen.insert c",
    "          extraReached := extraReached.push c.toString",
    "        continue",
    "    if ci.isAxiom && !leanFound.contains c && !declaredAxNames.contains c && !extraSeen.contains c then",
    "      extraSeen := extraSeen.insert c",
    "      extraReached := extraReached.push c.toString",
    "    todoNonUnit := todoNonUnit ++ ci.type.getUsedConstants",
    "    match ci with",
    "    | .defnInfo v => todoNonUnit := todoNonUnit ++ v.value.getUsedConstants",
    "    | .thmInfo v => todoNonUnit := todoNonUnit ++ v.value.getUsedConstants",
    "    | .opaqueInfo v => todoNonUnit := todoNonUnit ++ v.value.getUsedConstants",
    "    | .inductInfo v => todoNonUnit := todoNonUnit ++ v.ctors.toArray",
    "    | .ctorInfo v => todoNonUnit := todoNonUnit ++ #[v.induct]",
    "    | _ => pure ()",
  ] ++ envNameProbeLines queriesPath ++ [
    "  let mut propObjs : Array Json := #[]",
    "  for n in propNumsList do",
    "    let fullName := Name.mkStr3 \"Elements\" \"BookI\" s!\"Prop{n}\"",
    "    let mut fields : List (String × Json) := [(\"num\", Json.num n)]",
    "    match env.find? fullName, env.getModuleIdxFor? fullName with",
    "    | some _, some idx =>",
    "      let mod := env.header.moduleNames[idx.toNat]!",
    "      fields := fields ++ [(\"exists\", Json.bool true), (\"module\", Json.str mod.toString)]",
    "      if let some d ← findDocString? env fullName then",
    "        fields := fields ++ [(\"doc\", Json.str d)]",
    "      if let some r ← findDeclarationRanges? fullName then",
    "        let endLn := r.range.endPos.line",
    "        fields := fields ++ [(\"sel_end_line\", Json.num r.selectionRange.endPos.line),",
    "          (\"sel_end_col\", Json.num r.selectionRange.endPos.column), (\"end_line\", Json.num endLn)]",
    "        let mut nextLine? : Option Nat := none",
    "        if h : idx.toNat < env.header.moduleData.size then",
    "          for mName in env.header.moduleData[idx.toNat].constNames do",
    "            if mName != fullName then",
    "              if let some mr ← findDeclarationRanges? mName then",
    "                let st := mr.range.pos.line",
    "                if st > endLn then",
    "                  nextLine? := match nextLine? with",
    "                    | some cur => some (min cur st)",
    "                    | none => some st",
    "        if let some nl := nextLine? then",
    "          fields := fields ++ [(\"next_decl_line\", Json.num nl)]",
    "    | _, _ =>",
    "      fields := fields ++ [(\"exists\", Json.bool false)]",
    "    propObjs := propObjs.push (Json.mkObj fields)",
    "  let mut defIIEntries : Array (String × Json) := #[]",
    "  for n in propNumsList do",
    "    let fullName := Name.mkStr3 \"Elements\" \"BookI\" s!\"Prop{n}\"",
    "    if let (some _, some idx) := (env.find? fullName, env.getModuleIdxFor? fullName) then",
    "      let mut seeds : Array Name := #[fullName]",
    "      if let some rp ← findDeclarationRanges? fullName then",
    "        let posLe := fun (a b : Position) => a.line < b.line || (a.line == b.line && a.column ≤ b.column)",
    "        if h : idx.toNat < env.header.moduleData.size then",
    "          for mName in env.header.moduleData[idx.toNat].constNames do",
    "            if fullName.isPrefixOf mName && mName != fullName && !mName.isInternal then",
    "              if let some rm ← findDeclarationRanges? mName then",
    "                if posLe rp.range.pos rm.range.pos && posLe rm.range.endPos rp.range.endPos then",
    "                  seeds := seeds.push mName",
    "      let mut seenW : NameSet := {}",
    "      let mut todoW := seeds",
    "      let mut hitDefII : NameSet := {}",
    "      while h : todoW.size > 0 do",
    "        let c := todoW.back",
    "        todoW := todoW.pop",
    "        if seenW.contains c then continue",
    "        seenW := seenW.insert c",
    "        if defIIConsts.contains c then hitDefII := hitDefII.insert c",
    "        if let some mIdx := env.getModuleIdxFor? c then",
    "          if toolchain.contains env.header.moduleNames[mIdx.toNat]! then continue",
    "        let some ci := env.find? c | continue",
    "        for d in ci.type.getUsedConstants do",
    "          if !seenW.contains d then todoW := todoW.push d",
    "        if let some v := ci.value? (allowOpaque := true) then",
    "          for d in v.getUsedConstants do",
    "            if !seenW.contains d then todoW := todoW.push d",
    "      let sortedHits := (hitDefII.toList.map (·.toString)).toArray.qsort (· < ·)",
    "      defIIEntries := defIIEntries.push (s!\"I.{n}\", Json.arr (sortedHits.map Json.str))",
    s!"  let lockedList : List String := {lockListStr}",
    "  let mut entryBad : Array (String × Json) := #[]",
    "  let mut entryWalked : Array String := #[]",
    "  let mut frozenBinders : Array (String × Json) := #[]",
    "  let mut seenFrozenRef : Std.HashSet String := {}",
    "  let mut entryBinders : Array (String × Json) := #[]",
    "  let mut seenBinderRef : Std.HashSet String := {}",
    s!"  for (ref, nmStr) in ({frozenListStr} : List (String × String)) do",
    "    if !seenFrozenRef.contains ref then",
    "      seenFrozenRef := seenFrozenRef.insert ref",
    "      let nm := (nmStr.splitOn \".\").foldl Name.str Name.anonymous",
    "      if let some ci := env.find? nm then",
    "        let sig := v1BinderSig ci.type",
    "        frozenBinders := frozenBinders.push (ref, Json.str sig)",
    "        if !seenBinderRef.contains ref then",
    "          seenBinderRef := seenBinderRef.insert ref",
    "          entryBinders := entryBinders.push (ref, Json.str sig)",
    "  let mut lemmaClosures : Std.HashMap String (Std.HashSet String) := {}",
    "  let mut lemmaForeign : Std.HashMap String (Std.HashSet String) := {}",
    s!"  for (ref, nmStr) in ({entryListStr} : List (String × String)) do",
    "    let nm := (nmStr.splitOn \".\").foldl Name.str Name.anonymous",
    "    if env.contains nm then",
    "      if ref.startsWith \"I.\" then",
    -- T34 round 2: the modules the entry's own module imports, transitively, itself included (toolchain not entered)
    "        let rootLC := match env.getModuleIdxFor? nm with",
    "          | some ri => env.header.moduleNames[ri.toNat]!",
    "          | none => Name.anonymous",
    "        let mut insideLC : NameSet := {}",
    "        let mut impTodoLC : Array Name := #[rootLC]",
    "        while !impTodoLC.isEmpty do",
    "          let im := impTodoLC.back!",
    "          impTodoLC := impTodoLC.pop",
    "          if insideLC.contains im || toolchain.contains im then continue",
    "          insideLC := insideLC.insert im",
    "          if let some mi := env.getModuleIdx? im then",
    "            for imp in (env.header.moduleData[mi.toNat]!).imports do",
    "              impTodoLC := impTodoLC.push imp.module",
    "        let mut seenLC : NameSet := {}",
    "        let mut todoLC : Array Name := #[nm]",
    "        let mut filesLC := lemmaClosures.getD ref {}",
    "        let mut foreignLC := lemmaForeign.getD ref {}",
    "        while !todoLC.isEmpty do",
    "          let c := todoLC.back!",
    "          todoLC := todoLC.pop",
    "          if seenLC.contains c then continue",
    "          seenLC := seenLC.insert c",
    "          if c != nm && (v1IsBookMainEntry c || compNameSet.contains c) then continue",
    "          let some idx := env.getModuleIdxFor? c | continue",
    "          let mod := env.header.moduleNames[idx.toNat]!",
    "          if toolchain.contains mod then continue",
    -- Owned outside the imports: a copy Lean realized elsewhere. Neither recorded nor entered (its value is that
    -- module's copy); its source declaration inside the imports is walked in its place, or the file is foreign.
    "          if !insideLC.contains mod then",
    "            match v1SourceDecl env insideLC c with",
    "            | some src => todoLC := todoLC.push src",
    "            | none => foreignLC := foreignLC.insert (mod.toString.replace \".\" \"/\" ++ \".lean\")",
    "            continue",
    "          let some ci := env.find? c | continue",
    "          if !ci.isAxiom then",
    "            filesLC := filesLC.insert (mod.toString.replace \".\" \"/\" ++ \".lean\")",
    "          todoLC := todoLC ++ ci.type.getUsedConstants",
    "          if let some v := ci.value? (allowOpaque := true) then",
    "            todoLC := todoLC ++ v.getUsedConstants",
    "          match ci with",
    "          | .inductInfo v => todoLC := todoLC ++ v.ctors.toArray",
    "          | .ctorInfo v => todoLC := todoLC.push v.induct",
    "          | _ => pure ()",
    "        lemmaClosures := lemmaClosures.insert ref filesLC",
    "        if !foreignLC.isEmpty then lemmaForeign := lemmaForeign.insert ref foreignLC",
    "      entryWalked := entryWalked.push ref",
    "      let axs ← collectAxioms nm",
    "      let mut bad : Array String := #[]",
    "      for a in axs do",
    "        if a == ``sorryAx then bad := bad.push \"sorryAx\"",
    "        else if !leanFound.contains a then",
    "          let s := a.toString",
    "          let short := if s.startsWith \"Elements.\" then String.ofList (s.toList.drop 9) else s",
    "          if !lockedList.contains short && !lockedList.contains s then",
    "            bad := bad.push short",
    "      if !bad.isEmpty then",
    "        entryBad := entryBad.push (ref, Json.arr ((bad.qsort (· < ·)).map Json.str))",
    "  for pn in propNumsList do",
    "    let pNm := Name.mkStr3 \"Elements\" \"BookI\" s!\"Prop{pn}\"",
    "    let rMain := s!\"I.{pn}\"",
    "    if !seenBinderRef.contains rMain then",
    "      if let some ci := env.find? pNm then",
    "        seenBinderRef := seenBinderRef.insert rMain",
    "        entryBinders := entryBinders.push (rMain, Json.str (v1BinderSig ci.type))",
    "    let porNm := Name.str pNm \"porism\"",
    "    let rPor := s!\"I.{pn} Por.\"",
    "    if !seenBinderRef.contains rPor then",
    "      if let some ci := env.find? porNm then",
    "        seenBinderRef := seenBinderRef.insert rPor",
    "        entryBinders := entryBinders.push (rPor, Json.str (v1BinderSig ci.type))",
    "  for (c, r) in compList do",
    "    if (`Elements.BookI).isPrefixOf c && !seenBinderRef.contains r then",
    "      if let some ci := env.find? c then",
    "        seenBinderRef := seenBinderRef.insert r",
    "        entryBinders := entryBinders.push (r, Json.str (v1BinderSig ci.type))",
    "  let mut vocabPairs : Array (String × Json) := #[]",
    s!"  for vn in ({vocabListStr} : List String) do",
    "    let nm1 := ((\"Elements.\" ++ vn).splitOn \".\").foldl Name.str Name.anonymous",
    "    let nm2 := (vn.splitOn \".\").foldl Name.str Name.anonymous",
    "    let ci? := match env.find? nm1 with | some c => some c | none => env.find? nm2",
    "    if let some ci := ci? then",
    "      let kind := v1KindOf env ci",
    "      let ty ← Elab.Command.liftTermElabM <| withOptions v1PrintOptions do",
    "        return v1OneLine ((← Meta.ppExpr ci.type).pretty 100000)",
    "      let value ← match ci.value? (allowOpaque := true) with",
    "        | some v =>",
    "          if kind == \"def\" || kind == \"instance\" then do",
    "            let vs ← Elab.Command.liftTermElabM <| withOptions v1PrintOptions do",
    "              return v1OneLine ((← Meta.ppExpr v).pretty 100000)",
    "            pure s!\" := {vs}\"",
    "          else pure \"\"",
    "        | none => pure \"\"",
    "      vocabPairs := vocabPairs.push (vn, Json.str s!\"{kind} : {ty}{value}\")",
    "  let mut exByUnit : Std.HashMap String (Array Json) := {}",
    "  for pn in propNumsList do",
    "    exByUnit := exByUnit.insert s!\"I.{pn}\" #[]",
    "  for (cand, candMod) in candidateExLemmas do",
    "    let mut seenU : NameSet := {}",
    "    let mut todoU : Array Name := revUsers.getD cand #[]",
    "    let mut bookCallers : Std.HashSet String := {}",
    "    while h : todoU.size > 0 do",
    "      let u := todoU.back",
    "      todoU := todoU.pop",
    "      if seenU.contains u then continue",
    "      seenU := seenU.insert u",
    "      if let some mIdx := env.getModuleIdxFor? u then",
    "        let uMod := env.header.moduleNames[mIdx.toNat]!",
    "        if let some lbl := v1BookCallerLabel uMod then",
    "          bookCallers := bookCallers.insert lbl",
    "          continue",
    "      for p in revUsers.getD u #[] do",
    "        if !seenU.contains p then todoU := todoU.push p",
    "    if bookCallers.size == 1 then",
    "      let sole := bookCallers.toArray[0]!",
    "      if exByUnit.contains sole then",
    "        if let some dr ← findDeclarationRanges? cand then",
    "          let isDerivingAux := dr.range.pos == dr.selectionRange.pos && dr.range.endPos == dr.selectionRange.endPos &&",
    "            (inductRangesByMod.getD candMod #[]).any fun (iPos, iEnd) =>",
    "              v1PosLe iPos dr.range.pos && v1PosLe dr.range.endPos iEnd",
    "          if !isDerivingAux then",
    "            let item := Json.mkObj [",
    "              (\"name\", Json.str cand.toString),",
    "              (\"module\", Json.str candMod.toString),",
    "              (\"start_line\", Json.num dr.range.pos.line),",
    "              (\"end_line\", Json.num dr.range.endPos.line)",
    "            ]",
    "            exByUnit := exByUnit.insert sole ((exByUnit.getD sole #[]).push item)",
    "  let mut exclusiveJson : Array (String × Json) := #[]",
    "  for pn in propNumsList do",
    "    let k := s!\"I.{pn}\"",
    "    exclusiveJson := exclusiveJson.push (k, Json.arr (exByUnit.getD k #[]))",
    "  let mut propElabPairs : Array (String × Json) := #[]",
    s!"  for pn in ({elabListStr} : List Nat) do",
    "    enableInitializersExecution",
    "    let rel := s!\"Elements/BookI/Prop{v1Pad2 pn}.lean\"",
    "    let modNm := Name.mkStr3 \"Elements\" \"BookI\" s!\"Prop{v1Pad2 pn}\"",
    "    let propFullName := Name.mkStr3 \"Elements\" \"BookI\" s!\"Prop{pn}\"",
    "    let propRange? ← findDeclarationRanges? propFullName",
    "    let propStartLine := (propRange?.map (·.range.pos.line)).getD 1",
    "    let propEndLine := (propRange?.map (·.range.endPos.line)).getD 1000000",
    "    let propSelEndLine := (propRange?.map (·.selectionRange.endPos.line)).getD propStartLine",
    "    let srcTxt ← IO.FS.readFile rel",
    "    let inputCtx := Parser.mkInputContext srcTxt rel",
    "    let (header, parserState, headerMsgs) ← Parser.parseHeader inputCtx",
    "    let opts := Options.empty.setBool `Elab.async false",
    "    let (fEnv, headerMsgs2) ← Elab.processHeader header opts headerMsgs inputCtx (mainModule := modNm)",
    "    let cmdState := { Elab.Command.mkState fEnv headerMsgs2 opts with infoState := { enabled := true } }",
    "    let frontSt ← Elab.IO.processCommands inputCtx parserState cmdState",
    "    let elabOk := !frontSt.commandState.messages.hasErrors",
    "    let fileEnv := frontSt.commandState.env",
    "    let mut givenFVars : Std.HashMap FVarId String := {}",
    "    let mut headerParamPositions : Std.HashSet Nat := {}",
    "    let propDeclHit? := v1FindPropDeclStx frontSt.commandState.infoState.trees inputCtx.fileMap s!\"Prop{pn}\" propStartLine propEndLine",
    "    if let some (propTree, declStx) := propDeclHit? then",
    "      let mut elabParamSet : Std.HashSet String := {}",
    "      if let some propCi := fileEnv.find? propFullName then",
    "        for pnm in v1ForallParamNames propCi.type do",
    "          elabParamSet := elabParamSet.insert pnm",
    "      let declLo := ((declStx.getPos? true).map (·.byteIdx)).getD 0",
    "      let sigBinders? := match v1FindFirstKind ``Lean.Parser.Command.declSig declStx with",
    "        | some ds => some ds[0]",
    "        | none => (v1FindFirstKind ``Lean.Parser.Command.optDeclSig declStx).map (·[0])",
    "      let sigSpan? : Option (Nat × Nat) := sigBinders?.bind fun sb =>",
    "        match sb.getPos? true, sb.getTailPos? true with",
    "        | some pLo, some pHi => some (pLo.byteIdx, pHi.byteIdx)",
    "        | _, _ => none",
    "      let isParamPos := fun (bIdx : Nat) =>",
    "        (bIdx > 0 && bIdx < declLo) || match sigSpan? with | some (sLo, sHi) => sLo <= bIdx && bIdx < sHi | none => false",
    "      for (bIdx, fid, un) in v1CollectTreeBinders propTree isParamPos do",
    "        if elabParamSet.contains un then",
    "          givenFVars := givenFVars.insert fid un",
    "          headerParamPositions := headerParamPositions.insert bIdx",
    "      let fwdMap := v1WhereForwardedDecls fileEnv propFullName headerParamPositions.size",
    "      if !fwdMap.isEmpty then",
    "        for wd in v1FindAllKind ``Lean.Parser.Term.whereDecls declStx do",
    "          for ld in v1FindAllKind ``Lean.Parser.Term.letIdDecl wd do",
    "            let subBase := ld[0][0].getId.toString",
    "            let subFull := Name.str propFullName subBase",
    "            if let some fwdArr := fwdMap[subFull]? then",
    "              if let (some wLo, some wHi) := (ld[1].getPos? true, ld[1].getTailPos? true) then",
    "                let rawBs := v1CollectSpanBinders frontSt.commandState.infoState.trees wLo.byteIdx wHi.byteIdx",
    "                let mut byPos : Std.HashMap Nat (Array FVarId) := {}",
    "                let mut posList : Array Nat := #[]",
    "                for (bIdx, fid, _) in rawBs do",
    "                  if !byPos.contains bIdx then posList := posList.push bIdx",
    "                  byPos := byPos.insert bIdx ((byPos.getD bIdx #[]).push fid)",
    "                let sortedPos := posList.qsort (· < ·)",
    "                if fwdArr.size >= sortedPos.size then",
    "                  let off := fwdArr.size - sortedPos.size",
    "                  for k in [:sortedPos.size] do",
    "                    if let some origNm := fwdArr[off + k]! then",
    "                      for fid in byPos.getD sortedPos[k]! #[] do",
    "                        givenFVars := givenFVars.insert fid origNm",
    "    let mut elabSt : V1ElabAcc := {}",
    "    for tree in frontSt.commandState.infoState.trees do",
    "      let (nextSt, _, _) := v1WalkInfoTree fileEnv inputCtx.fileMap givenFVars 0 false tree elabSt",
    "      elabSt := nextSt",
    "    for (fid, (un, ln, col, _)) in elabSt.tacBinders.toList do",
    "      if !elabSt.termBinderFids.contains fid then",
    "        elabSt := v1PushBinder fid un ln col elabSt",
    "    let eObj := Json.mkObj [",
    "      (\"ok\", Json.bool elabOk),",
    "      (\"const_refs\", Json.arr elabSt.cRefArr),",
    "      (\"binders\", Json.arr elabSt.bArr),",
    "      (\"uses\", Json.arr elabSt.uArr),",
    "      (\"postulate1_calls\", Json.arr elabSt.p1Arr)",
    "    ]",
    "    propElabPairs := propElabPairs.push (toString pn, eObj)",
    "  let obj := Json.mkObj [",
    "    (\"sorry_decls\", Json.arr ((directSorry.qsort (· < ·)).map Json.str)),",
    "    (\"reached_sorry\", Json.bool reachedSorry),",
    "    (\"non_unit_reached_sorry\", Json.bool nonUnitReachedSorry),",
    "    (\"sorry_mods\", Json.arr ((sorryMods.toArray.qsort (· < ·)).map Json.str)),",
    "    (\"sorry_decl_mods\", Json.arr (sorryDeclMods.map fun (d, m) => Json.arr #[Json.str d, Json.str m])),",
    "    (\"declared_axioms\", Json.mkObj ((declaredAxioms.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, Json.str v))),",
    "    (\"declared_axiom_mods\", Json.mkObj ((declaredAxMods.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => (k, Json.str v))),",
    "    (\"extra_reached_axioms\", Json.arr ((extraReached.qsort (· < ·)).map Json.str)),",
    "    (\"vocab\", Json.mkObj vocabPairs.toList),",
    "    (\"names\", Json.arr ((nameSet.toArray.qsort (· < ·)).map Json.str)),",
    "    (\"deprecated\", Json.mkObj (deprecatedNames.toList.map fun (k, v) => (k, Json.str v))),",
    "    (\"props\", Json.arr propObjs),",
    "    (\"prop_elab\", Json.mkObj propElabPairs.toList),",
    "    (\"exists_decls\", Json.arr ((existsDecls.qsort (· < ·)).map Json.str)),",
    "    (\"theorem_names\", Json.arr ((theoremNames.qsort (· < ·)).map Json.str)),",
    "    (\"def_ii_reached\", Json.mkObj defIIEntries.toList),",
    "    (\"exclusive_lemmas\", Json.mkObj exclusiveJson.toList),",
    "    (\"entry_bad_axioms\", Json.mkObj entryBad.toList),",
    "    (\"entry_walked\", Json.arr (entryWalked.map Json.str)),",
    "    (\"lemma_closure\", Json.mkObj ((lemmaClosures.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (r, fs) => (r, Json.arr ((fs.toArray.qsort (· < ·)).map Json.str)))),",
    "    (\"lemma_closure_foreign\", Json.mkObj ((lemmaForeign.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (r, fs) => (r, Json.arr ((fs.toArray.qsort (· < ·)).map Json.str)))),",
    "    (\"frozen_stmt_binders\", Json.mkObj frozenBinders.toList),",
    "    (\"entry_stmt_binders\", Json.mkObj entryBinders.toList),",
    "    (\"book_i_entries\", Json.arr (bookIEntries.map Json.str)),",
    "    (\"companions_walked\", Json.bool compWalked),",
    "    (\"companions_count\", Json.num compCount),",
    "    (\"companions_errs\", Json.arr (compErrs.map Json.str))",
    "  ]",
    s!"  IO.FS.writeFile \"{escapeLeanStr outPath.toString}\" (obj.compress ++ \"\\n\")",
    "",
    "#eval v1RunProbe"
  ])

private def fileDigestEntry (tree : System.FilePath) (rel : String) : IO (String × String) := do
  let p := tree / rel
  if !(← isRegularFile p) then return (rel, "absent")
  let bytes ← IO.FS.readBinFile p
  return (rel, Base.Sha256.digest bytes)

private def dirFilesDigestEntries (tree : System.FilePath) (dirRel : String) : IO (Array (String × String)) := do
  let d := tree / dirRel
  if !(← isPathDir d) then return #[]
  let rels ← walkRegularFiles d defaultSkipDirs
  let mut out : Array (String × String) := #[]
  for sub in rels do
    out := out.push (← fileDigestEntry tree s!"{dirRel}/{sub}")
  return out

private def pushUniqueStr (arr : Array String) (s : String) : Array String :=
  if arr.contains s then arr else arr.push s

private def readFreshFactsOutput (p : System.FilePath) : IO (Except String Base.Value) := do
  let kind ← try pure (← p.symlinkMetadata).type catch e =>
    match e with
    | .noFileOrDirectory .. => return .error "input_missing: facts output is absent"
    | _ => return .error s!"input_unreadable: facts output: {e}"
  if kind != .file then return .error "input_unreadable: facts output is not a regular file"
  let txt ← match ← readUtf8File p with
    | .ok s => pure s
    | .error e => return .error s!"input_unreadable: facts output: {e}"
  if (trimStr txt).isEmpty then return .error "input_empty: facts output is empty"
  return (parseJsonStr txt).mapError (fun e => s!"input_malformed: facts output: {e}")

private def parseFactsPropositions (doc : Base.Value) :
    Std.HashMap String Base.Value × Array String × Nat × Std.HashMap String Nat := Id.run do
  let some arr := valField? doc "propositions" >>= valList?
    | return ({}, #[], 1, {})
  let mut byRef : Std.HashMap String Base.Value := {}
  let mut dupRefs : Array String := #[]
  let mut badEntries : Nat := 0
  let mut countByRef : Std.HashMap String Nat := {}
  for entry in arr do
    match valFieldStr? entry "ref" with
    | some ref =>
      if (trimStr ref).isEmpty then
        badEntries := badEntries + 1
      else
        let prev := countByRef.getD ref 0
        countByRef := countByRef.insert ref (prev + 1)
        if byRef.contains ref then
          dupRefs := pushUniqueStr dupRefs ref
        else
          byRef := byRef.insert ref entry
    | none =>
      badEntries := badEntries + 1
  return (byRef, dupRefs, badEntries, countByRef)

private def computeFactsGlobalDigest (units : Array BookIUnit)
    (freshByRef committedByRef : Std.HashMap String Base.Value)
    (committedFacts? : Option Base.Value) (committedFactsErr? : Option String)
    (committedDupRefs : Array String) (committedBad : Nat) : String := Id.run do
  let some cj := committedFacts?
    | return Base.Sha256.digest ("err:" ++ committedFactsErr?.getD "missing").toUTF8
  let mut owned : Std.HashSet String := {}
  for u in units do
    owned := owned.insert u.short
    for m in #[freshByRef, committedByRef] do
      if let some ent := m[u.short]? then
        for ar in (valField? ent "attached" >>= valList?).getD #[] |>.filterMap valStr? do
          owned := owned.insert ar
  let mut buf := ByteArray.empty
  let topPairs := (valDict? cj).getD #[] |>.filter (fun p => p.1 != "propositions")
  let mut topMap : Std.HashMap String Base.Value := {}
  let mut topKeys : Array String := #[]
  for (k, v) in topPairs do
    if !topMap.contains k then topKeys := topKeys.push k
    topMap := topMap.insert k v
  for k in sortStrs topKeys do
    let vb := match topMap[k]? with
      | some v => (cjBytes v).toOption.getD ("err".toUTF8)
      | none => "none".toUTF8
    buf := buf ++ ("top:" ++ k).toUTF8 ++ ByteArray.mk #[0] ++ vb ++ ByteArray.mk #[0]
  let mut extraRefs : Array String := #[]
  for (r, _) in committedByRef.toList do
    if !owned.contains r then extraRefs := extraRefs.push r
  for r in sortStrs extraRefs do
    let vb := match committedByRef[r]? with
      | some v => (cjBytes v).toOption.getD ("err".toUTF8)
      | none => "none".toUTF8
    buf := buf ++ ("extra:" ++ r).toUTF8 ++ ByteArray.mk #[0] ++ vb ++ ByteArray.mk #[0]
  buf := buf ++ s!"dup:{String.intercalate "," (sortStrs committedDupRefs).toList}:bad:{committedBad}".toUTF8
  return Base.Sha256.digest buf

private def computeNodeDigests (tree : System.FilePath) (units : Array BookIUnit)
    (nodeFiles : Std.HashMap String (Array String))
    (heathDir? : Option System.FilePath)
    (freshByRef committedByRef : Std.HashMap String Base.Value)
    (committedCountByRef : Std.HashMap String Nat)
    (frozenStmtBinders entryStmtBinders : Std.HashMap String String)
    (factsGlobalDigest : String) : IO (Std.HashMap String (Array (String × String))) := do
  let mut heathEntries : Array (String × String) := #[]
  if let some hd := heathDir? then
    if ← isPathDir hd then
      let rels ← walkRegularFiles hd defaultSkipDirs
      heathEntries := heathEntries.push ("heath:source", "present")
      for sub in rels do
        let p := hd / sub
        if ← isRegularFile p then
          let bytes ← IO.FS.readBinFile p
          heathEntries := heathEntries.push ("heath/" ++ sub, Base.Sha256.digest bytes)
  if heathEntries.isEmpty then
    heathEntries := #[("heath:source", "absent")]

  let mut fileHashCache : Std.HashMap String String := {}
  let mut m : Std.HashMap String (Array (String × String)) := {}

  let digestFileList := fun (rels : Array String) (cache : Std.HashMap String String) => do
    let mut c := cache
    let mut entries : Array (String × String) := #[]
    for rel in rels do
      let dig ← match c[rel]? with
        | some d => pure d
        | none =>
          let (_, d) ← fileDigestEntry tree rel
          c := c.insert rel d
          pure d
      entries := entries.push (rel, dig)
    pure (entries, c)

  for (nd, rels) in nodeFiles.toList do
    if nd.startsWith "statement:" || nd.startsWith "facts:" || nd == "facts" || nd.startsWith "heath:" then continue
    let (entries, c') ← digestFileList rels fileHashCache
    fileHashCache := c'
    m := m.insert nd entries

  m := m.insert "facts" #[("facts:global", factsGlobalDigest)]

  for u in units do
    m := m.insert s!"heath:{u.short}" heathEntries

    let ownRefs := match freshByRef[u.short]? with
      | some e => #[u.short] ++ ((valField? e "attached" >>= valList?).getD #[] |>.filterMap valStr?)
      | none => #[u.short]
    let mut stmtPairs : Array (String × String) := #[]
    for r in ownRefs do
      let s := (freshByRef[r]? >>= fun e => valFieldStr? e "statement").getD "absent"
      stmtPairs := stmtPairs.push (s!"stmt:{r}", Base.Sha256.digest s.toUTF8)
      let bsig := frozenStmtBinders.getD r (entryStmtBinders.getD r "")
      stmtPairs := stmtPairs.push (s!"stmt_binders:{r}", Base.Sha256.digest bsig.toUTF8)
    m := m.insert s!"statement:{u.short}" stmtPairs

    let mut factsPairs : Array (String × String) := #[]
    for r in ownRefs do
      let cnt := committedCountByRef.getD r 0
      let dig := match committedByRef[r]? with
        | some ce =>
          let base := (cjDigest ce).toOption.getD "invalid"
          if cnt > 1 then s!"{base}#dup{cnt}" else base
        | none => "absent"
      factsPairs := factsPairs.push (s!"facts:{r}", dig)
    m := m.insert s!"facts:{u.short}" factsPairs

  return m

private def gatherMdFileChecks (tree : System.FilePath) (rel : String)
    (extraNs : Array String)
    (errs : Array String) (checks : Array NameCheck) (qm : Std.HashMap String (Array String)) :
    IO (Array String × Array NameCheck × Std.HashMap String (Array String)) := do
  let addQuery := fun (m : Std.HashMap String (Array String)) (key : String) (segs : Array String) =>
    if m.contains key then m else m.insert key segs
  match ← readUtf8File (tree / rel) with
  | .error e => return (errs.push e, checks, qm)
  | .ok text =>
    let mut checks' := checks
    let mut qm' := qm
    for (lineNo, isReviewed, span) in extractCodeSpansMultiline text true do
      for (id, segs) in extractCitationIds span do
        if isFileNameSpan id || leanBuiltins.contains id then continue
        if isReviewed && isHexCommitHash id then continue
        qm' := addQuery qm' id segs
        for ns in extraNs do
          let nsSegs := (ns.splitOn ".").toArray ++ segs
          qm' := addQuery qm' (ns ++ "." ++ id) nsSegs
        checks' := checks'.push { rel, lineNo, id, extraNs, allowShortLocal := false }
    return (errs, checks', qm')

/-- Every name check of Book I's pages, Lean comments and commentary. Step e14-r90 (S5 r90 F4): `skipDirs` is the run's
    preflight skip list (`buildChainCtx`): in production it holds `.v1-inputs`, so no Markdown under a `.v1-inputs/`
    folder (`mishnah/I/.v1-inputs/probe.md`) is listed or read by this function's walks; in fixture mode it is
    `defaultSkipDirs`, as before. (`gatherNameChecks`, called first, walks `book/I` and `Elements/BookI` with
    `defaultSkipDirs` but reads through the guarded tree reader, which refuses any path through `.v1-inputs`: a file
    there is a gather error, never read.) -/
private def gatherAllBookICommentaryChecks (tree : System.FilePath)
    (nodeFiles : Std.HashMap String (Array String)) (skipDirs : List String) :
    IO (Array String × Array NameCheck × Std.HashMap String (Array String)) := do
  let (errs0, checks0, qm0) ← gatherNameChecks tree
  let mut errs := errs0
  let mut checks := checks0
  let mut qm := qm0
  let mut seenRels : Std.HashSet String := {}
  for nc in checks0 do seenRels := seenRels.insert nc.rel
  let bookDir := tree / "book/I"
  if ← isPathDir bookDir then
    for fn in (← walkRegularFiles bookDir skipDirs).filter (·.endsWith ".md") do
      seenRels := seenRels.insert s!"book/I/{fn}"

  for dir in #["mishnah/I", "reading/I"] do
    let d := tree / dir
    if !(← isPathDir d) then continue
    let files := (← walkRegularFiles d skipDirs).filter (·.endsWith ".md")
    for fn in files do
      let rel := s!"{dir}/{fn}"
      seenRels := seenRels.insert rel
      let extraNs := bookExtraNsForMdRel rel
      (errs, checks, qm) ← gatherMdFileChecks tree rel extraNs errs checks qm

  if ← isRegularFile (tree / "mishnah/intro/I.md") then
    seenRels := seenRels.insert "mishnah/intro/I.md"
    let extraNs := bookExtraNsForMdRel "mishnah/intro/I.md"
    (errs, checks, qm) ← gatherMdFileChecks tree "mishnah/intro/I.md" extraNs errs checks qm

  -- Also scan any Book I unit-owned .md files outside standard filenames (e.g. reading/I/01-extra.md)
  -- R594 (K1): release v1 checks cover Book I pages only; never sweep Book II/III pages into v1.
  for (nd, rels) in nodeFiles.toList do
    if nd.startsWith "commentary:" || nd.startsWith "page:" || nd == "index" then
      for rel in rels do
        if rel.endsWith ".md" && isBookIMdRel rel && !seenRels.contains rel && (← isRegularFile (tree / rel)) then
          seenRels := seenRels.insert rel
          let mut extraNs := bookExtraNsForMdRel rel
          if nd.startsWith "commentary:I." || nd.startsWith "page:I." then
            let rest := (nd.splitOn "I.").getLast!
            if let some n := rest.toNat? then
              let pNs := s!"Elements.BookI.Prop{n}"
              if !extraNs.contains pNs then extraNs := extraNs.push pNs
          (errs, checks, qm) ← gatherMdFileChecks tree rel extraNs errs checks qm

  return (errs, checks, qm)

private def modToRelLean (mod : String) : String :=
  (mod.replace "." "/") ++ ".lean"

private def isUnitPropModule (propNums : Array Nat) (mod : String) : Bool :=
  propNums.any fun n => mod == s!"Elements.BookI.Prop{pad2 n}"

private def isAuditModule (mod : String) : Bool :=
  mod == "Audit" || mod.startsWith "Audit."

-- `isCoreFoundationModule` moved to `V1/Chain/Types.lean` (same namespace).

private def buildModuleSet (lake : String) (work : System.FilePath)
    (env : Array (String × Option String)) (mods : Array String)
    (timeoutMs? : Option Nat := none) :
    IO (Bool × Bool × String × Array String × Std.HashMap String String × Std.HashSet String) := do
  if mods.isEmpty then return (true, false, "", #[], {}, {})
  let res ← runProcTimed lake (#["build"] ++ mods) (some work) env timeoutMs?
  let log := res.stdout ++ "\n" ++ res.stderr
  if res.timedOut then
    let mut failMap : Std.HashMap String String := {}
    let mut toSet : Std.HashSet String := {}
    for m in mods do
      failMap := failMap.insert m "timeout: lake build exceeded time limit"
      toSet := toSet.insert m
    return (false, true, "timeout: lake build exceeded time limit", #[], failMap, toSet)
  if res.exitCode == 0 then
    return (true, false, log, mods, {}, {})
  let mut suspect : Std.HashSet String := {}
  for m in mods do
    let rel := modToRelLean m
    if (log.splitOn rel).length > 1 then
      suspect := suspect.insert m
  let nonSuspect := mods.filter (!suspect.contains ·)
  let mut okMods : Array String := #[]
  let mut failMap : Std.HashMap String String := {}
  let mut toSet : Std.HashSet String := {}
  let mut anyTimedOut := false
  let mut remaining := mods
  if !nonSuspect.isEmpty && nonSuspect.size < mods.size then
    let nRes ← runProcTimed lake (#["build"] ++ nonSuspect) (some work) env timeoutMs?
    if !nRes.timedOut && nRes.exitCode == 0 then
      okMods := okMods ++ nonSuspect
      remaining := mods.filter (suspect.contains ·)
  for m in remaining do
    let mRes ← runProcTimed lake #["build", m] (some work) env timeoutMs?
    if mRes.timedOut then
      anyTimedOut := true
      toSet := toSet.insert m
      failMap := failMap.insert m s!"timeout: lake build {m} exceeded time limit"
    else if mRes.exitCode == 0 then
      okMods := okMods.push m
    else
      let mLog := trimStr (mRes.stdout ++ "\n" ++ mRes.stderr)
      failMap := failMap.insert m (tailLines mLog 12)
  return (failMap.isEmpty, anyTimedOut, log, okMods, failMap, toSet)

def buildChainCtx (tree work : System.FilePath) (heathOpt? : Option System.FilePath := none)
    (requireAll48 : Bool := true) (timeoutMs? : Option Nat := none)
    (bindersOpt? : Option System.FilePath := none)
    (stepTimeouts : StepTimeouts := {})
    (inputOpts : InputOpts := {}) :
    IO (Except String ChainCtx) := do
  if !(← isPathDir tree) then
    return .error s!"not a directory: {tree}"
  -- Reject links before any producer can follow a tree-relative path through them.
  -- Production must not inspect fixture-only subtrees, even during this validation (nor while gathering commentary
  -- names: step e14-r90, S5 r90 F4, `gatherAllBookICommentaryChecks` below walks with the same list).
  let skips := defaultSkipDirs ++ (if requireAll48 then [".v1-inputs"] else [])
  try
    for (rel, kind) in ← walkTreeEntries tree skips checkerRootSkipDirs true do
      if kind != .file then
        return .error s!"input_unreadable:{rel}: symlink or special tree entry"
  catch e => return .error s!"input_unreadable:tree: {e}"
  if ← workOverlapsTree tree work then
    return .error s!"work directory overlaps source tree: {work}"
  -- E1 (hole 2): every input from outside the tree goes through the one resolver, before anything is read; a
  -- production run (`requireAll48`) reads none of them from the judged tree, Heath's text included (E15 delta 3).
  let outside ← match ← resolveOutsideInputs tree
      { inputOpts with
        heath? := if inputOpts.absentInputs.contains "--heath" then none else inputOpts.heath? <|> heathOpt?
        fixtureMode := !requireAll48 } with
    | .ok oi => pure oi
    | .error e => return .error e
  -- Validate the selected map, including an installation default or a directory alias, before loading the tree.
  -- Keep a missing-map error as the existing E02 finding; containment is a bad input of the whole run.
  let bindersPath ← resolveFrozenBindersPath (some tree) bindersOpt? (!requireAll48)
  if requireAll48 then
    if let .ok b := bindersPath then
      try
        if ← inJudgedTree tree b then
          return .error s!"--binders {b} lies inside the tree being judged; a production run reads it only from outside the tree"
      catch e => return .error s!"--binders: cannot validate selected map {b}: {e}"
  let units ← match ← loadBookIUnits tree requireAll48 with
    | .ok us => pure us
    | .error e => return .error e

  syncTreeToWork tree work checkerRootSkipDirs true
  let targets ← match ← discoverShippedTargets work with
    | .ok ts => pure ts
    | .error e => return .error e

  let (lockData?, lockErr?) ←
    match ← parseLockData (tree / "Certificate/axioms.lock") with
    | .ok ld => pure (some ld, none)
    | .error e => pure (none, some e)

  let (frozenBinders?, frozenBindersErr?) ← match bindersPath with
    | .error e => pure (none, some e)
    | .ok bp =>
      match ← parseFrozenBindersToml bp with
      | .ok fb => pure (some fb, none)
      | .error e => pure (none, some e)

  let heathStore ← match ← loadHeathTextStore tree outside.heathDir? with
    | .ok hs => pure hs
    | .error e => return .error e

  let lake ← resolveTool "lake"
  let leanchecker ← resolveTool "leanchecker"
  let env ← cleanToolEnv
  let propNums := units.map (·.num)

  let buildLimit ← resolveStepTimeoutMs "build" timeoutMs? stepTimeouts
  let releaseLimit ← resolveStepTimeoutMs "release_i" timeoutMs? stepTimeouts
  let factsLimit ← resolveStepTimeoutMs "facts" timeoutMs? stepTimeouts
  let envAuditLimit ← resolveStepTimeoutMs "env_audit" timeoutMs? stepTimeouts

  let bRes ← runProcTimed lake (#["build"] ++ targets.buildModules) (some work) env (some buildLimit)
  let buildTimedOut := bRes.timedOut
  let buildLog := if buildTimedOut then "timeout: lake build exceeded time limit" else bRes.stdout ++ "\n" ++ bRes.stderr
  let buildOk := !buildTimedOut && bRes.exitCode == 0
  let buildSorry := !buildTimedOut && containsSorryWarning buildLog

  let mut foundationBuildOk := buildOk
  let mut foundationBuildTimedOut := buildTimedOut
  let mut foundationBuildLog := buildLog
  let mut auditBuildOk := buildOk
  let mut auditBuildTimedOut := buildTimedOut
  let mut builtModules : Array String := if buildOk then targets.buildModules else #[]
  let mut failedBuildMods : Std.HashMap String String := {}
  let mut timedOutMods : Std.HashSet String := {}

  if buildTimedOut then
    for m in targets.buildModules do
      failedBuildMods := failedBuildMods.insert m "timeout: lake build exceeded time limit"
      timedOutMods := timedOutMods.insert m
  else if !buildOk then
    let coreMods := targets.buildModules.filter (isCoreFoundationModule propNums ·)
    let (fOk, fTo, fLog, coreBuilt, coreFails, coreToSet) ← buildModuleSet lake work env coreMods (some buildLimit)
    foundationBuildOk := fOk
    foundationBuildTimedOut := fTo
    foundationBuildLog := fLog
    builtModules := builtModules ++ coreBuilt
    for (k, v) in coreFails.toList do failedBuildMods := failedBuildMods.insert k v
    for m in coreToSet.toArray do timedOutMods := timedOutMods.insert m

    let auditMods := targets.buildModules.filter isAuditModule
    let (aOk, aTo, _, auditBuilt, auditFails, auditToSet) ← buildModuleSet lake work env auditMods (some buildLimit)
    auditBuildOk := aOk
    auditBuildTimedOut := aTo
    builtModules := builtModules ++ auditBuilt
    for (k, v) in auditFails.toList do failedBuildMods := failedBuildMods.insert k v
    for m in auditToSet.toArray do timedOutMods := timedOutMods.insert m

    let unitMods := targets.buildModules.filter (isUnitPropModule propNums ·)
    let (_, _, _, unitBuilt, unitFails, unitToSet) ← buildModuleSet lake work env unitMods (some buildLimit)
    builtModules := builtModules ++ unitBuilt
    for (k, v) in unitFails.toList do failedBuildMods := failedBuildMods.insert k v
    for m in unitToSet.toArray do timedOutMods := timedOutMods.insert m

    for extraM in targets.buildModules do
      if !coreMods.contains extraM && !auditMods.contains extraM && !unitMods.contains extraM then
        let mRes ← runProcTimed lake #["build", extraM] (some work) env (some buildLimit)
        if mRes.timedOut then
          timedOutMods := timedOutMods.insert extraM
          failedBuildMods := failedBuildMods.insert extraM s!"timeout: lake build {extraM} exceeded time limit"
        else if mRes.exitCode == 0 then
          builtModules := builtModules.push extraM
        else
          failedBuildMods := failedBuildMods.insert extraM (tailLines (mRes.stdout ++ "\n" ++ mRes.stderr) 12)

  let releaseRunRes? ←
    if buildOk && (← isRegularFile (work / "Certificate/ReleaseI.lean")) then
      let rRes ← runProcTimed lake #["env", "lean", "Certificate/ReleaseI.lean"] (some work) env (some releaseLimit)
      pure (some rRes)
    else
      pure none

  let factsWorkPath := work / "facts.json"
  try IO.FS.removeFile factsWorkPath catch _ => pure ()
  let (factsOutcome, freshFacts?, freshByRef, freshFactsDupRefs, freshFactsBadEntries) ←
    if buildOk && (← isRegularFile (work / "Certificate/Facts.lean")) then
      let fRes ← runProcTimed lake #["env", "lean", "Certificate/Facts.lean"] (some work) env (some factsLimit)
      if fRes.timedOut then
        pure (.timeout "facts" "timeout: Certificate/Facts.lean exceeded time limit", none, {}, #[], 0)
      else
        let fLog := fRes.stdout ++ "\n" ++ fRes.stderr
        if fRes.exitCode == 0 then
          match ← readFreshFactsOutput factsWorkPath with
          | .ok fj =>
            let (byRef, dups, bads, _) := parseFactsPropositions fj
            pure (.pass, some fj, byRef, dups, bads)
          | .error e => pure (.fail e, none, {}, #[], 0)
        else
          pure (.fail (tailLines fLog 15), none, {}, #[], 0)
    else if buildTimedOut then
      pure (.timeout "build" "timeout: lake build exceeded time limit", none, {}, #[], 0)
    else if !buildOk then
      pure (.fail "lake build failed", none, {}, #[], 0)
    else
      pure (.fail "missing Certificate/Facts.lean", none, {}, #[], 0)

  let (committedFacts?, committedByRef, committedFactsDupRefs, committedFactsBadEntries, committedCountByRef, committedFactsErr?) ←
    if ← isRegularFile (tree / "facts.json") then
      match ← readUtf8File (tree / "facts.json") with
      | .error e => pure (none, {}, #[], 0, {}, some e)
      | .ok txt =>
        match parseJsonStr txt with
        | .error e => pure (none, {}, #[], 0, {}, some s!"committed facts.json: {e}")
        | .ok cj =>
          let (byRef, dups, bads, cnts) := parseFactsPropositions cj
          pure (some cj, byRef, dups, bads, cnts, none)
    else
      pure (none, {}, #[], 0, {}, some "missing committed facts.json")

  let factsGlobalDigest := computeFactsGlobalDigest units freshByRef committedByRef
    committedFacts? committedFactsErr? committedFactsDupRefs committedFactsBadEntries

  let (nodeFiles, fileToNodes) ← resolveNodeFiles tree units
  let (nameGatherErrs, nameChecks, queryMap) ← gatherAllBookICommentaryChecks tree nodeFiles skips

  -- Hole 1: extract frozen binder signatures directly from approved FrozenBinderEntry.name,
  -- completely independently of facts.json, and record facts.json's ref -> normalized name
  -- separately so any facts reference/name disagreement is caught as red.
  let mut factsNameByRef : Std.HashMap String String := {}
  for (_, e) in freshByRef.toList do
    if let (some r, some nm) := (valFieldStr? e "ref", valFieldStr? e "name") then
      if r.startsWith "I." then
        factsNameByRef := factsNameByRef.insert r (normalizeElementsName nm)
  let mut frozenPairs : Array (String × String) := #[]
  if let some fb := frozenBinders? then
    for ref in fb.order do
      if let some ent := fb.entries[ref]? then
        frozenPairs := frozenPairs.push (ent.ref, normalizeElementsName ent.name)
  let mut entryPairs : Array (String × String) := #[]
  let mut seenEP : Std.HashSet String := {}
  let addEP := fun (eps : Array (String × String)) (seen : Std.HashSet String) (r nm : String) =>
    let k := r ++ "\x00" ++ nm
    if seen.contains k then (eps, seen) else (eps.push (r, nm), seen.insert k)
  for (r, nm) in frozenPairs do
    let (eps', seen') := addEP entryPairs seenEP r nm
    entryPairs := eps'; seenEP := seen'
  for u in units do
    let (eps', seen') := addEP entryPairs seenEP u.short s!"Elements.BookI.Prop{u.num}"
    entryPairs := eps'; seenEP := seen'
  for (r, nm) in factsNameByRef.toList do
    let (eps', seen') := addEP entryPairs seenEP r nm
    entryPairs := eps'; seenEP := seen'

  let lockedAxioms := match lockData? with
    | some ld => ld.axioms.map (·.1)
    | none => #[]
  let vocabNames := match lockData?.bind (·.vocabulary?) with
    | some vs => vs.map (·.1)
    | none => #[]
  let elabPropNums := propNums.filter fun n =>
    builtModules.contains s!"Elements.BookI.Prop{pad2 n}"

  let mut envAudit? : Option EnvAudit := none
  let mut envAuditErr? : Option String := none
  let mut envAuditTimedOut : Bool := false
  let mut declaredAxiomMods : Std.HashMap String String := {}
  let mut sorryMods : Std.HashSet String := {}
  let mut sorryDeclMods : Array (String × String) := #[]
  let mut nonUnitAuditReachedSorry : Bool := false
  let mut entryBadAxioms : Std.HashMap String (Array String) := {}
  let mut entryWalked : Std.HashSet String := {}
  let mut bookIEntries : Array String := #[]
  let mut frozenStmtBinders : Std.HashMap String String := {}
  let mut entryStmtBinders : Std.HashMap String String := {}
  let mut vocabMap : Std.HashMap String String := {}
  let mut envNames : Std.HashSet String := {}
  let mut lemmaClosure : Std.HashMap String (Array String) := {}
  let mut lemmaClosureForeign : Std.HashMap String (Array String) := {}
  let mut deprecatedNames : Std.HashMap String String := {}
  let mut propMetaMap : Std.HashMap Nat PropDeclMeta := {}
  let mut propElabMap : Std.HashMap Nat PropElabInfo := {}
  let mut existsDecls : Std.HashSet String := {}
  let mut theoremNames : Std.HashSet String := {}
  let mut defIIReached : Std.HashMap String (Array String) := {}
  let mut exclusiveLemmas : Std.HashMap String (Array ExclusiveLemma) := {}
  let mut companionsInfo : CompanionCheckInfo := {}

  if !builtModules.isEmpty then
    let resolvedWork ← IO.FS.realPath work
    let qPath := resolvedWork / ".v1-chain-queries.txt"
    let oPath := resolvedWork / ".v1-chain-probe.json"
    let pPath := resolvedWork / ".v1-chain-probe.lean"
    try IO.FS.removeFile oPath catch _ => pure ()
    let qLines := queryMap.toArray.toList.map fun (k, segs) => String.intercalate "\t" (k :: segs.toList)
    IO.FS.writeFile qPath (String.intercalate "\n" qLines ++ "\n")
    IO.FS.writeFile pPath (mkChainProbeSource builtModules qPath oPath propNums elabPropNums entryPairs frozenPairs lockedAxioms vocabNames)
    let aRes ← runProcTimed lake #["env", "lean", pPath.toString] (some work) env (some envAuditLimit)
    let probeTxtRes ←
      if aRes.timedOut then
        envAuditTimedOut := true
        pure (.error "timeout: chain env probe exceeded time limit")
      else if aRes.exitCode == 0 then
        readUtf8File oPath
      else
        pure (.error (tailLines (aRes.stdout ++ "\n" ++ aRes.stderr) 15))
    for tmp in #[qPath, oPath, pPath] do
      try IO.FS.removeFile tmp catch _ => pure ()
    match probeTxtRes with
    | .error e => envAuditErr? := some (if envAuditTimedOut then e else s!"chain env probe failed: {e}")
    | .ok pTxt =>
      match parseEnvAudit pTxt with
      | .error e => envAuditErr? := some e
      | .ok aud => envAudit? := some aud
      match parseJsonStr pTxt with
      | .error e => envAuditErr? := some e
      | .ok doc =>
        nonUnitAuditReachedSorry := (valField? doc "non_unit_reached_sorry") == some (.bool true)
        if let some amDict := valField? doc "declared_axiom_mods" >>= valDict? then
          for (ak, mv) in amDict do
            if let some ms := valStr? mv then declaredAxiomMods := declaredAxiomMods.insert ak ms
        if let some arr := valField? doc "sorry_mods" >>= valList? then
          for mv in arr do
            if let some ms := valStr? mv then sorryMods := sorryMods.insert ms
        if let some arr := valField? doc "sorry_decl_mods" >>= valList? then
          for pairVal in arr do
            if let some pair := valList? pairVal then
              if pair.size >= 2 then
                if let (some dn, some mn) := (valStr? pair[0]!, valStr? pair[1]!) then
                  sorryDeclMods := sorryDeclMods.push (dn, mn)
        if let some vDict := valField? doc "vocab" >>= valDict? then
          for (vk, vv) in vDict do
            if let some vs := valStr? vv then vocabMap := vocabMap.insert vk vs
        if let some arr := valField? doc "names" >>= valList? then
          for nv in arr do
            if let some ns := valStr? nv then envNames := envNames.insert ns
        if let some pairs := valField? doc "deprecated" >>= valDict? then
          for (k, v) in pairs do
            if let some s := valStr? v then deprecatedNames := deprecatedNames.insert k s
        if let some closures := valField? doc "lemma_closure" >>= valDict? then
          for (ref, v) in closures do
            if let some paths := valList? v then
              if paths.all (fun p => (valStr? p).isSome) then
                lemmaClosure := lemmaClosure.insert ref (paths.filterMap valStr?)
        if let some foreign := valField? doc "lemma_closure_foreign" >>= valDict? then
          for (ref, v) in foreign do
            let ps := (valList? v).getD #[]
            let fs := ps.filterMap valStr?
            -- a malformed list still fails closed: E10 reports `lemmas_foreign` for the ref
            lemmaClosureForeign := lemmaClosureForeign.insert ref (if fs.isEmpty || fs.size != ps.size then fs.push "?" else fs)
        if let some arr := valField? doc "exists_decls" >>= valList? then
          for ev in arr do
            if let some es := valStr? ev then existsDecls := existsDecls.insert es
        if let some arr := valField? doc "theorem_names" >>= valList? then
          for ev in arr do
            if let some es := valStr? ev then theoremNames := theoremNames.insert es
        if let some arr := valField? doc "book_i_entries" >>= valList? then
          for ev in arr do
            if let some es := valStr? ev then bookIEntries := pushUniqueStr bookIEntries es
        if let some fbDict := valField? doc "frozen_stmt_binders" >>= valDict? then
          for (ref, bv) in fbDict do
            if let some bs := valStr? bv then frozenStmtBinders := frozenStmtBinders.insert ref bs
        if let some sbDict := valField? doc "entry_stmt_binders" >>= valDict? then
          for (ref, bv) in sbDict do
            if let some bs := valStr? bv then entryStmtBinders := entryStmtBinders.insert ref bs
        if let some propsArr := valField? doc "props" >>= valList? then
          for pv in propsArr do
            let some num := (valField? pv "num" >>= Base.Value.integer?).map Int.toNat | continue
            let exists_ := (valField? pv "exists") == some (.bool true)
            let module := (valFieldStr? pv "module").getD ""
            let doc? := valFieldStr? pv "doc"
            let selEndLine := ((valField? pv "sel_end_line" >>= Base.Value.integer?).map Int.toNat).getD 0
            let selEndCol := ((valField? pv "sel_end_col" >>= Base.Value.integer?).map Int.toNat).getD 0
            let endLine := ((valField? pv "end_line" >>= Base.Value.integer?).map Int.toNat).getD 0
            let nextDeclLine? := (valField? pv "next_decl_line" >>= Base.Value.integer?).map Int.toNat
            propMetaMap := propMetaMap.insert num { exists_, module, doc?, selEndLine, selEndCol, endLine, nextDeclLine? }
        if let some peDict := valField? doc "prop_elab" >>= valDict? then
          for (numStr, ev) in peDict do
            let some num := numStr.toNat? | continue
            let ok := (valField? ev "ok") == some (.bool true)
            let mut constRefs : Array ConstRef := #[]
            if let some crArr := valField? ev "const_refs" >>= valList? then
              for item in crArr do
                if let some ps := valList? item then
                  if ps.size >= 2 then
                    if let (some lnI, some nm) := (Base.Value.integer? ps[0]!, valStr? ps[1]!) then
                      constRefs := constRefs.push { line := Int.toNat lnI, name := nm }
            let mut fvarBinders : Array FVarBinder := #[]
            if let some fbArr := valField? ev "binders" >>= valList? then
              for item in fbArr do
                if let some ps := valList? item then
                  if ps.size >= 4 then
                    if let (some fid, some un, some lnI, some colI) :=
                        (valStr? ps[0]!, valStr? ps[1]!, Base.Value.integer? ps[2]!, Base.Value.integer? ps[3]!) then
                      fvarBinders := fvarBinders.push { fid, userName := un, line := Int.toNat lnI, col := Int.toNat colI }
            let mut fvarUses : Array FVarUse := #[]
            if let some fuArr := valField? ev "uses" >>= valList? then
              for item in fuArr do
                if let some ps := valList? item then
                  if ps.size >= 3 then
                    if let (some fid, some lnI, some colI) :=
                        (valStr? ps[0]!, Base.Value.integer? ps[1]!, Base.Value.integer? ps[2]!) then
                      fvarUses := fvarUses.push { fid, line := Int.toNat lnI, col := Int.toNat colI }
            let mut postulate1Calls : Array Postulate1Call := #[]
            if let some p1Arr := valField? ev "postulate1_calls" >>= valList? then
              for item in p1Arr do
                if let some ps := valList? item then
                  if ps.size >= 4 then
                    if let (some lnI, .bool isG, some p1, some p2) :=
                        (Base.Value.integer? ps[0]!, ps[1]!, valStr? ps[2]!, valStr? ps[3]!) then
                      postulate1Calls := postulate1Calls.push { line := Int.toNat lnI, bothGiven := isG, pt1 := p1, pt2 := p2 }
                  else if ps.size >= 2 then
                    if let (some lnI, .bool isG) := (Base.Value.integer? ps[0]!, ps[1]!) then
                      postulate1Calls := postulate1Calls.push { line := Int.toNat lnI, bothGiven := isG }
            propElabMap := propElabMap.insert num { ok, constRefs, fvarBinders, fvarUses, postulate1Calls }
        if let some ebDict := valField? doc "entry_bad_axioms" >>= valDict? then
          for (ref, arrVal) in ebDict do
            let xs := (valList? arrVal).getD #[] |>.filterMap valStr?
            let baseRef := (ref.splitOn " ").headD ref
            entryBadAxioms := entryBadAxioms.insert baseRef ((entryBadAxioms.getD baseRef #[]) ++ xs)
        if let some ewArr := valField? doc "entry_walked" >>= valList? then
          for rv in ewArr do
            if let some rs := valStr? rv then
              let baseRef := (rs.splitOn " ").headD rs
              entryWalked := entryWalked.insert baseRef
        if let some diDict := valField? doc "def_ii_reached" >>= valDict? then
          for (ref, arrVal) in diDict do
            let xs := (valList? arrVal).getD #[] |>.filterMap valStr?
            defIIReached := defIIReached.insert ref xs
        if let some exDict := valField? doc "exclusive_lemmas" >>= valDict? then
          for (ref, arrVal) in exDict do
            let mut lems : Array ExclusiveLemma := #[]
            for lv in (valList? arrVal).getD #[] do
              if let (some nm, some md, some sl, some el) := (
                  valFieldStr? lv "name",
                  valFieldStr? lv "module",
                  (valField? lv "start_line" >>= Base.Value.integer?).map Int.toNat,
                  (valField? lv "end_line" >>= Base.Value.integer?).map Int.toNat) then
                lems := lems.push { name := nm, module := md, startLine := sl, endLine := el }
            exclusiveLemmas := exclusiveLemmas.insert ref lems
        let walked := (valField? doc "companions_walked") == some (.bool true)
        let listedCount := ((valField? doc "companions_count" >>= Base.Value.integer?).map Int.toNat).getD 0
        let errs := (valField? doc "companions_errs" >>= valList?).getD #[] |>.filterMap valStr?
        companionsInfo := { walked, listedCount, errs }
  else
    envAuditTimedOut := buildTimedOut
    envAuditErr? := some (if buildTimedOut then "timeout: lake build exceeded time limit" else "lake build failed")

  let mut expectedBookIEntries : Array String := #[]
  for u in units do expectedBookIEntries := pushUniqueStr expectedBookIEntries u.short
  for er in bookIEntries do expectedBookIEntries := pushUniqueStr expectedBookIEntries er
  for (r, _) in freshByRef.toList do
    if r.startsWith "I." then expectedBookIEntries := pushUniqueStr expectedBookIEntries r

  let (releaseReport, releaseTimedOut) : ReleaseIReport × Bool :=
    match releaseRunRes? with
    | some rRes =>
      if rRes.timedOut then
        ({ exitZero := false, timedOut := true, protocolErrs := #["timeout: Certificate/ReleaseI.lean exceeded time limit"] }, true)
      else
        let rLog := rRes.stdout ++ "\n" ++ rRes.stderr
        (parseReleaseIOutput rRes.exitCode rLog expectedBookIEntries, false)
    | none =>
      if buildTimedOut then
        ({ exitZero := false, timedOut := true, protocolErrs := #["timeout: lake build exceeded time limit"] }, false)
      else if !buildOk then
        ({ exitZero := false, protocolErrs := #["lake build failed"] }, false)
      else
        ({ exitZero := false, protocolErrs := #["missing Certificate/ReleaseI.lean"] }, false)

  let releaseExitZero :=
    !releaseTimedOut && releaseReport.exitZero && releaseReport.protocolErrs.isEmpty &&
    releaseReport.globalFails.isEmpty && releaseReport.unitFails.isEmpty
  let releaseGlobalErrs := releaseReport.globalFails.map ReleaseIFinding.msg ++ releaseReport.protocolErrs
  let mut releaseUnitErrs : Std.HashMap String (Array String) := {}
  for (uRef, fs) in releaseReport.unitFails.toList do
    releaseUnitErrs := releaseUnitErrs.insert uRef (fs.map ReleaseIFinding.msg)

  -- Lazy per-context kernel check: runs fresh `leanchecker --fresh` once for this single `ChainCtx`
  -- on this fixed tree when first needed by `foundations_lock`, `prove_kernel`, or `overlaps_audit`.
  let kernelStateRef ← IO.mkRef (none : Option ChainKernelState)

  -- Hole 8 (K1): pass the Book I release's allowed Markdown source set into link checking so that
  -- cut mode (presence of MANIFEST.tsv) can never widen the release's books.
  let mut releaseLinkRels : Array String := #[]
  for dir in #["book/I", "heath/I", "mishnah/I", "reading/I"] do
    if ← isPathDir (tree / dir) then
      for sub in ← walkRegularFiles (tree / dir) defaultSkipDirs do
        if sub.endsWith ".md" then
          releaseLinkRels := pushUniqueStr releaseLinkRels s!"{dir}/{sub}"
  if ← isRegularFile (tree / "mishnah/intro/I.md") then
    releaseLinkRels := pushUniqueStr releaseLinkRels "mishnah/intro/I.md"
  for (nd, rels) in nodeFiles.toList do
    if nd.startsWith "commentary:" || nd.startsWith "page:" || nd.startsWith "text:" || nd == "index" then
      for rel in rels do
        if rel.endsWith ".md" && isBookIMdRel rel then
          releaseLinkRels := pushUniqueStr releaseLinkRels rel

  let (linksStructured, _, _) ← checkBookILinksStructured tree (some releaseLinkRels)
  let linksErrs := linksStructured.map BookILinkFinding.msg
  let (unitErrs, _) ← checkUnitsOwnership tree requireAll48
  let (overlapHeadingOk, overlapRows, overlapParseErrs) ← parseOverlapsCatalogue tree
  let nodeDigests ← computeNodeDigests tree units nodeFiles heathStore.dir?
    freshByRef committedByRef committedCountByRef frozenStmtBinders entryStmtBinders factsGlobalDigest
  -- E1 (hole 7): the policy, checker, evidence-packet and public-docs nodes, digest only, kept apart from `nodeDigests`.
  let checkerRoot? ← checkerInstallRoot?
  let inputDigests ← inputNodeDigests units outside checkerRoot? (some tree)
  -- E1: what every core reads, built once from the same producers as `CoreIn.load`.
  let inputs := V1.Controls.CoreIn.assemble tree units nodeFiles fileToNodes heathStore outside unitErrs
    overlapHeadingOk overlapRows overlapParseErrs timeoutMs? stepTimeouts

  return .ok {
    tree, work, units, targets, lockData?, lockErr?, frozenBinders?, frozenBindersErr?,
    buildOk, buildTimedOut, foundationBuildOk, foundationBuildTimedOut, foundationBuildLog,
    auditBuildOk, auditBuildTimedOut, failedBuildMods, timedOutMods, builtModules,
    buildSorry, buildLog,
    releaseReport, releaseTimedOut, releaseExitZero, releaseGlobalErrs, releaseUnitErrs,
    factsOutcome, freshFacts?, freshByRef, freshFactsDupRefs, freshFactsBadEntries,
    committedFacts?, committedByRef, committedFactsDupRefs, committedFactsBadEntries, committedFactsErr?,
    factsGlobalDigest,
    envAudit?, envAuditErr?, envAuditTimedOut, declaredAxiomMods, sorryMods, sorryDeclMods, nonUnitAuditReachedSorry,
    entryBadAxioms, entryWalked, bookIEntries := expectedBookIEntries, frozenStmtBinders, entryStmtBinders, factsNameByRef, vocabMap,
    envNames, theoremNames, lemmaClosure, lemmaClosureForeign, deprecatedNames, propMetaMap, propElabMap, existsDecls, defIIReached, exclusiveLemmas, companionsInfo,
    nameChecks, nameGatherErrs,
    kernelStateRef? := some kernelStateRef,
    kernelLake := lake,
    kernelChecker := leanchecker,
    kernelEnv := env,
    kernelTimeoutMs? := timeoutMs?,
    kernelStepTimeouts := stepTimeouts,
    linksErrs, linksStructured, unitErrs,
    overlapHeadingOk, overlapRows, overlapParseErrs,
    heathStore, nodeFiles, fileToNodes, heathDir? := heathStore.dir?, nodeDigests, inputDigests, inputs
  }

/-- Execute the fresh `leanchecker --fresh` check once for this `ChainCtx` (memoized only inside
    this single context on one fixed tree, never across runs or trees), retaining every root's
    `StepOutcome` (`pass`, `fail`, or `timeout`) independently so a timeout never erases a failure. -/
def ensureKernelChecked (ctx : ChainCtx) : IO ChainKernelState := do
  if let some ref := ctx.kernelStateRef? then
    if let some cached ← ref.get then
      return cached
  let mut outcomes : Std.HashMap String StepOutcome := {}
  if ctx.buildOk then
    let kRes ← runKernelCheck ctx.kernelLake ctx.kernelChecker ctx.work ctx.kernelEnv
      ctx.targets.checkerRoots ctx.kernelTimeoutMs? ctx.kernelStepTimeouts
    for (root, o) in kRes.outcomes do
      outcomes := outcomes.insert root o
  else if !ctx.buildTimedOut && !ctx.builtModules.isEmpty then
    let kRes ← runKernelCheck ctx.kernelLake ctx.kernelChecker ctx.work ctx.kernelEnv
      ctx.builtModules ctx.kernelTimeoutMs? ctx.kernelStepTimeouts
    for (m, o) in kRes.outcomes do
      outcomes := outcomes.insert m o
  let st : ChainKernelState := { outcomes }
  if let some ref := ctx.kernelStateRef? then
    ref.set (some st)
  return st

end V1.Chain
