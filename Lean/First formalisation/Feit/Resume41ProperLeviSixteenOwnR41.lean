import Feit.AxiomGate
import Feit.ProperLeviRegularCarrierR41
import Feit.ProperLeviRegularQuotientR41
import Feit.ProperLeviRegularFiberActionR41
import Feit.ProperLeviRegularLowerInputsR41

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularCarrierR41 `Feit.ProperLeviRegularCarrierR41.regular_factor
  unless declaration.toString == "_private.Feit.ProperLeviRegularCarrierR41.0.Feit.ProperLeviRegularCarrierR41.regular_factor" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularCarrierR41 `Feit.ProperLeviRegularCarrierR41.action_kernel
  unless declaration.toString == "_private.Feit.ProperLeviRegularCarrierR41.0.Feit.ProperLeviRegularCarrierR41.action_kernel" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularCarrierR41.original_stabilizer_geometry
  unless declaration.toString == "Feit.ProperLeviRegularCarrierR41.original_stabilizer_geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularQuotientR41.original_pi_linkage
  unless declaration.toString == "Feit.ProperLeviRegularQuotientR41.original_pi_linkage" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.overFiniteLimits
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.groupFiniteLimits
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularFiberActionR41 `Feit.ProperLeviRegularFiberActionR41.product_inner
  unless declaration.toString == "_private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.product_inner" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularFiberActionR41 `Feit.ProperLeviRegularFiberActionR41.product_centralizer
  unless declaration.toString == "_private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.product_centralizer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.normal_restriction
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.normal_restriction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.normal_on_lift
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.normal_on_lift" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.diagonal_identity
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.diagonal_identity" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularLowerInputsR41.original_lower_inputs
  unless declaration.toString == "Feit.ProperLeviRegularLowerInputsR41.original_lower_inputs" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.action
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.action" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.normalAction
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.normalAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularFiberActionR41 `Feit.ProperLeviRegularFiberActionR41.ambientInclusion
  unless declaration.toString == "_private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.ambientInclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.restrictedAction
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.restrictedAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ProperLeviRegularCarrierR41, `Feit.ProperLeviRegularQuotientR41, `Feit.ProperLeviRegularFiberActionR41, `Feit.ProperLeviRegularLowerInputsR41] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularCarrierR41 `Feit.ProperLeviRegularCarrierR41.regular_factor
  unless declaration.toString == "_private.Feit.ProperLeviRegularCarrierR41.0.Feit.ProperLeviRegularCarrierR41.regular_factor" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularCarrierR41 `Feit.ProperLeviRegularCarrierR41.action_kernel
  unless declaration.toString == "_private.Feit.ProperLeviRegularCarrierR41.0.Feit.ProperLeviRegularCarrierR41.action_kernel" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviRegularCarrierR41.original_stabilizer_geometry
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviRegularQuotientR41.original_pi_linkage
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviRegularFiberActionR41.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviRegularFiberActionR41.groupFiniteLimits
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularFiberActionR41 `Feit.ProperLeviRegularFiberActionR41.product_inner
  unless declaration.toString == "_private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.product_inner" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularFiberActionR41 `Feit.ProperLeviRegularFiberActionR41.product_centralizer
  unless declaration.toString == "_private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.product_centralizer" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviRegularFiberActionR41.normal_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviRegularFiberActionR41.normal_on_lift
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviRegularFiberActionR41.diagonal_identity
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviRegularLowerInputsR41.original_lower_inputs
run_cmd do
  let declaration := `Feit.ProperLeviRegularCarrierR41.original_stabilizer_geometry
  unless declaration.toString == "Feit.ProperLeviRegularCarrierR41.original_stabilizer_geometry" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularQuotientR41.original_pi_linkage
  unless declaration.toString == "Feit.ProperLeviRegularQuotientR41.original_pi_linkage" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.overFiniteLimits
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.overFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.groupFiniteLimits
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.groupFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.action
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.action" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.normalAction
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.normalAction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.restrictedAction
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.restrictedAction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.normal_restriction
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.normal_restriction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.normal_on_lift
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.normal_on_lift" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularFiberActionR41.diagonal_identity
  unless declaration.toString == "Feit.ProperLeviRegularFiberActionR41.diagonal_identity" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.ProperLeviRegularLowerInputsR41.original_lower_inputs
  unless declaration.toString == "Feit.ProperLeviRegularLowerInputsR41.original_lower_inputs" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularFiberActionR41 `Feit.ProperLeviRegularFiberActionR41.ambientInclusion
  unless declaration.toString == "_private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.ambientInclusion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ProperLeviRegularFiberActionR41.action"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ProperLeviRegularFiberActionR41.action
run_cmd do
  logInfo "FEIT_BODY_END Feit.ProperLeviRegularFiberActionR41.action"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ProperLeviRegularFiberActionR41.normalAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ProperLeviRegularFiberActionR41.normalAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.ProperLeviRegularFiberActionR41.normalAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.ambientInclusion"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularFiberActionR41 `Feit.ProperLeviRegularFiberActionR41.ambientInclusion
  unless declaration.toString == "_private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.ambientInclusion" do
    throwError "Exact private body name mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing private body declaration"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand
    (← `(set_option pp.deepTerms true in
          set_option pp.explicit false in
          set_option pp.fullNames true in
          set_option pp.funBinderTypes true in
          set_option pp.proofs false in
          set_option pp.all false in
          #print $target))
run_cmd do
  logInfo "FEIT_BODY_END _private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.ambientInclusion"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ProperLeviRegularFiberActionR41.restrictedAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ProperLeviRegularFiberActionR41.restrictedAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.ProperLeviRegularFiberActionR41.restrictedAction"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularCarrierR41 `Feit.ProperLeviRegularCarrierR41.regular_factor
  unless declaration.toString == "_private.Feit.ProperLeviRegularCarrierR41.0.Feit.ProperLeviRegularCarrierR41.regular_factor" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularCarrierR41 `Feit.ProperLeviRegularCarrierR41.action_kernel
  unless declaration.toString == "_private.Feit.ProperLeviRegularCarrierR41.0.Feit.ProperLeviRegularCarrierR41.action_kernel" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.ProperLeviRegularCarrierR41.original_stabilizer_geometry
feit_assert_only_standard_axioms Feit.ProperLeviRegularQuotientR41.original_pi_linkage
feit_assert_only_standard_axioms Feit.ProperLeviRegularFiberActionR41.overFiniteLimits
feit_assert_only_standard_axioms Feit.ProperLeviRegularFiberActionR41.groupFiniteLimits
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularFiberActionR41 `Feit.ProperLeviRegularFiberActionR41.product_inner
  unless declaration.toString == "_private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.product_inner" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularFiberActionR41 `Feit.ProperLeviRegularFiberActionR41.product_centralizer
  unless declaration.toString == "_private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.product_centralizer" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.ProperLeviRegularFiberActionR41.normal_restriction
feit_assert_only_standard_axioms Feit.ProperLeviRegularFiberActionR41.normal_on_lift
feit_assert_only_standard_axioms Feit.ProperLeviRegularFiberActionR41.diagonal_identity
feit_assert_only_standard_axioms Feit.ProperLeviRegularLowerInputsR41.original_lower_inputs
feit_assert_only_standard_axioms Feit.ProperLeviRegularFiberActionR41.action
feit_assert_only_standard_axioms Feit.ProperLeviRegularFiberActionR41.normalAction
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.ProperLeviRegularFiberActionR41 `Feit.ProperLeviRegularFiberActionR41.ambientInclusion
  unless declaration.toString == "_private.Feit.ProperLeviRegularFiberActionR41.0.Feit.ProperLeviRegularFiberActionR41.ambientInclusion" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.ProperLeviRegularFiberActionR41.restrictedAction
feit_assert_module_axioms Feit.ProperLeviRegularCarrierR41
feit_assert_module_axioms Feit.ProperLeviRegularQuotientR41
feit_assert_module_axioms Feit.ProperLeviRegularFiberActionR41
feit_assert_module_axioms Feit.ProperLeviRegularLowerInputsR41
