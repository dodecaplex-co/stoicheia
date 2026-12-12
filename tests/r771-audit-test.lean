import Audit.Ties
import Elements.Foundations.Tacit.Superposition
import Lean

set_option warningAsError true

example : (∃ _ : Unit, True) ∧
    ¬ (∀ avoid : List Unit, ∃ P : Unit, P ∉ avoid) :=
  Audit.exists_point_plain_counterexample

example : (∀ _ : Unit, ∃ _ : Unit, True) ∧
    ¬ (∀ (_ : Unit) (avoid : List Unit), ∃ P : Unit, True ∧ P ∉ avoid) :=
  Audit.exists_point_on_line_plain_counterexample

example : (∀ _ : Unit, ∃ _ : Unit, True) ∧
    ¬ (∀ (_ : Unit) (avoid : List Unit), ∃ P : Unit, True ∧ P ∉ avoid) :=
  Audit.exists_point_inside_circle_plain_counterexample

/-- info: 'Audit.exists_point_plain_counterexample' does not depend on any axioms -/
#guard_msgs in
#print axioms Audit.exists_point_plain_counterexample

/-- info: 'Audit.exists_point_on_line_plain_counterexample' does not depend on any axioms -/
#guard_msgs in
#print axioms Audit.exists_point_on_line_plain_counterexample

/-- info: 'Audit.exists_point_inside_circle_plain_counterexample' does not depend on any axioms -/
#guard_msgs in
#print axioms Audit.exists_point_inside_circle_plain_counterexample

/- The interpretation below assigns Unit to points, lines, circles and each kind of
magnitude, True to incidence, interior and centre, and False to circumference,
betweenness, same side and strict comparison (Lean: tests/r771-audit-test.lean:40).
It unfolds the definitions in each actual axiom type, preserving its quantifiers,
and kernel-checks its interpreted statement (Lean: tests/r771-audit-test.lean:81). -/

open Lean Elab Meta

run_cmd do
  let singleton_primitives : TermElabM (Array (Name × Expr)) := do
    let terms : Array (Name × TSyntax `term) := #[
      (``Elements.Point, ← `(Unit)),
      (``Elements.Line, ← `(Unit)),
      (``Elements.Circle, ← `(Unit)),
      (``Elements.Magnitude, ← `(fun (_ : Elements.Kind) => Unit)),
      (``Elements.OnLine, ← `(fun (_ _ : Unit) => True)),
      (``Elements.InsideCircle, ← `(fun (_ _ : Unit) => True)),
      (``Elements.Centre, ← `(fun (_ _ : Unit) => True)),
      (``Elements.OnCircle, ← `(fun (_ _ : Unit) => False)),
      (``Elements.Between, ← `(fun (_ _ _ : Unit) => False)),
      (``Elements.SameSide, ← `(fun (_ _ _ : Unit) => False)),
      (``Elements.Magnitude.zero, ← `(fun {_k : Elements.Kind} => ())),
      (``Elements.Magnitude.add, ← `(fun {_k : Elements.Kind} (_ _ : Unit) => ())),
      (``Elements.Magnitude.lt, ← `(fun {_k : Elements.Kind} (_ _ : Unit) => False)),
      (``Elements.len, ← `(fun (_ _ : Unit) => ())),
      (``Elements.ang, ← `(fun (_ _ _ : Unit) => ())),
      (``Elements.area, ← `(fun (_ _ _ : Unit) => ())),
      (``Elements.rightAngle, ← `(()))]
    terms.mapM fun (name, term) => return (name, ← Term.elabTerm term none)
  -- The interpretation, as a loop inside this command: the file declares nothing (B-91; R819).
  let singleton_interpret (primitives : Array (Name × Expr)) (e : Expr) : TermElabM Expr := do
    let geometry (n : Name) : Bool :=
      n.getRoot == `Elements && n != ``Elements.Kind && !(`Elements.Kind).isPrefixOf n
    let mut e := e
    for _ in [0:256] do
      let pending := e.getUsedConstants.filter geometry
      if pending.isEmpty then return e
      let env ← getEnv
      for n in pending do
        unless primitives.any (·.1 == n) || (env.find? n matches some (.defnInfo _)) do
          throwError "uninterpreted geometry constant: {n}"
      e := e.replace fun
        | .const n levels =>
          if let some (_, value) := primitives.find? (fun entry => entry.1 == n) then some value
          else if !geometry n then none
          else match env.find? n with
            | some (.defnInfo d) => some (d.value.instantiateLevelParams d.levelParams levels)
            | _ => none
        | _ => none
    throwError "the interpretation did not close in 256 rounds"
  let env ← getEnv
  let failures := #[
    (``Elements.Tacit.exists_point, ``Audit.exists_point_plain_counterexample),
    (``Elements.Tacit.exists_point_on_line, ``Audit.exists_point_on_line_plain_counterexample),
    (``Elements.Tacit.exists_point_inside_circle,
      ``Audit.exists_point_inside_circle_plain_counterexample)]
  let excluded := failures.map Prod.fst
  for (axiomName, counterexample) in failures do
    let (type, value) ← Command.liftTermElabM do
      let primitives ← singleton_primitives
      let interpreted ← singleton_interpret primitives (← getConstInfo axiomName).type
      let type := mkApp (mkConst ``Not) interpreted
      let value ← mkAppM ``And.right #[mkConst counterexample]
      unless ← isDefEq (← inferType value) type do
        throwError "counterexample does not refute the interpreted type of {axiomName}"
      return (type, value)
    Command.liftCoreM <| addDecl <| .thmDecl {
      name := `R771SingletonFailure ++ axiomName, levelParams := [], type, value }
    unless (← Command.liftCoreM (collectAxioms counterexample)).isEmpty do
      throwError "counterexample used an axiom: {counterexample}"
  let axioms := env.constants.toList.filterMap fun (n, ci) =>
    if n.getRoot == `Elements && !excluded.contains n then
      match ci with
      | .axiomInfo _ => some n
      | _ => none
    else none
  unless axioms.length == 39 do
    throwError "expected 39 remaining geometry axioms, got {axioms.length}"
  for n in axioms do
    let (type, value) ← Command.liftTermElabM do
      let primitives ← singleton_primitives
      let type ← singleton_interpret primitives (← getConstInfo n).type
      let value ← Term.elabTerm
        (← `(by simp [LT.lt, OfNat.ofNat, HAdd.hAdd, Add.add])) (some type)
      Term.synthesizeSyntheticMVarsNoPostponing
      return (type, ← instantiateMVars value)
    let name := `R771Singleton ++ n
    Command.liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
    for axiomName in ← Command.liftCoreM (collectAxioms name) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "singleton proof of {n} used {axiomName}"

  logInfo "r771-audit-test: PASS (39 remaining axioms; three singleton counterexamples; no avoid-list dependencies)"
