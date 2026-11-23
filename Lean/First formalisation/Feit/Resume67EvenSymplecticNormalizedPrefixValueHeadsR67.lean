import Feit.AxiomGate
import Feit.EvenSymplecticNormalizedMatchedPrefixR67

/-! Bounded read-only heads of the exact cached witness and seven generated
helpers. This diagnostic proves no dependency guard or manuscript conclusion. -/
open Lean Meta Elab Command
set_option Elab.async false

run_cmd do
  let moduleName := `Feit.EvenSymplecticNormalizedMatchedPrefixR67
  let ns := `Feit.EvenSymplecticNormalizedMatchedR67
  let witness := Lean.mkPrivateNameCore moduleName (ns ++ `original_character_witness)
  let names := #[witness] ++ #[`_proof_1, `_proof_2, `_proof_3, `_proof_4,
    `_proof_5, `_proof_6, `_proof_7].map (fun suffix => witness ++ suffix)
  let tag (e : Expr) : String :=
    match e with
    | .const n _ => s!"const:{n}"
    | .bvar i => s!"bvar:{i}"
    | .fvar _ => "fvar"
    | .mvar _ => "mvar"
    | .sort _ => "sort"
    | .lam .. => "lambda"
    | .forallE .. => "forall"
    | .letE .. => "let"
    | .app .. => "application"
    | .mdata .. => "metadata"
    | .proj n i _ => s!"projection:{n}:{i}"
    | .lit .. => "literal"
  -- Each inspected raw node is charged, including repeated nodes. No reduction,
  -- type inference, metavariable instantiation or external body expansion.
  let inspect (initial : Expr) (used : Nat) :
      CommandElabM (String × Array Expr × Nat × String) := do
    let mut current := initial
    let mut nodes := used
    let mut steps := 0
    let mut path := ""
    let mut leading := true
    while leading do
      if steps >= 256 || nodes >= 8192 then
        throwError "Diagnostic raw-head bound reached (256 local / 8192 total); no acceptance"
      steps := steps + 1
      nodes := nodes + 1
      match current with
      | .lam _ _ body _ => current := body; path := path ++ "L"
      | .mdata _ body => current := body; path := path ++ "M"
      | .letE _ _ _ body _ => current := body; path := path ++ "B"
      | _ => leading := false
    let mut arguments : Array Expr := #[]
    let mut peeling := true
    while peeling do
      if steps >= 256 || nodes >= 8192 then
        throwError "Diagnostic raw-spine bound reached (256 local / 8192 total); no acceptance"
      steps := steps + 1
      nodes := nodes + 1
      match current with
      | .app fn arg =>
        arguments := arguments.push arg
        current := fn
        path := path ++ "F"
      | _ => peeling := false
    return (tag current, arguments.reverse, nodes, path)
  let mut nodes := 0
  let mut lines := 0
  let mut values : Array (Name × Expr) := #[]
  let emit (line : String) : CommandElabM Unit := do
    if line.length > 768 then
      throwError "Diagnostic line exceeds768 characters; no acceptance"
    logInfo line
  for name in names do
    let info ← getConstInfo name
    let some value := info.value? (allowOpaque := true)
      | throwError "Diagnostic selected helper has no stored VALUE: {name}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar &&
        !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Diagnostic selected helper has a raw TYPE/VALUE placeholder: {name}"
    emit s!"FEIT_VALUE_HEAD_FLAGS {name} typeSorry=false typeSynthetic=false typeMVar=false typeFVar=false valueSorry=false valueSynthetic=false valueMVar=false valueFVar=false"
    lines := lines + 1
    values := values.push (name, value)
  for (name, value) in values do
    if lines + 9 > 80 then throwError "Diagnostic exceeds80 lines; no acceptance"
    let (head, arguments, count, path) ← inspect value nodes
    nodes := count
    emit s!"FEIT_VALUE_HEAD {name} path={path} head={head} arguments={arguments.size}"
    lines := lines + 1
    -- All argument positions are zero-based in ordinary left-to-right order.
    -- Only the first four and last four argument heads are inspected.
    for i in [:arguments.size] do
      if i < 4 || arguments.size <= i + 4 then
        let (argHead, argArgs, count, argPath) ← inspect arguments[i]! nodes
        nodes := count
        emit s!"FEIT_VALUE_ARGUMENT {name} position={i}/{arguments.size} path={argPath} head={argHead} arguments={argArgs.size}"
        lines := lines + 1
  if lines > 80 then throwError "Diagnostic line accounting exceeded80; no acceptance"
  logInfo m!"FEIT_VALUE_HEAD_DIAGNOSTIC_ONLY declarations=8 lines={lines} rawNodeVisits={nodes} noDependencyAcceptance=true"
