import Feit.AxiomGate
import Feit.SplitDOriginalGraphFactorR38

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalGraphFactorR38 `Feit.SplitDOriginalGraphFactorR38.original_graph_preimage
  unless declaration.toString == "_private.Feit.SplitDOriginalGraphFactorR38.0.Feit.SplitDOriginalGraphFactorR38.original_graph_preimage" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalGraphFactorR38 `Feit.SplitDOriginalGraphFactorR38.selected_graph_transport
  unless declaration.toString == "_private.Feit.SplitDOriginalGraphFactorR38.0.Feit.SplitDOriginalGraphFactorR38.selected_graph_transport" do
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
  let declaration := `Feit.SplitDOriginalGraphFactorR38.graph_factor_extension
  unless declaration.toString == "Feit.SplitDOriginalGraphFactorR38.graph_factor_extension" do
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
  for moduleName in #[`Feit.SplitDOriginalGraphFactorR38] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalGraphFactorR38 `Feit.SplitDOriginalGraphFactorR38.original_graph_preimage
  unless declaration.toString == "_private.Feit.SplitDOriginalGraphFactorR38.0.Feit.SplitDOriginalGraphFactorR38.original_graph_preimage" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalGraphFactorR38 `Feit.SplitDOriginalGraphFactorR38.selected_graph_transport
  unless declaration.toString == "_private.Feit.SplitDOriginalGraphFactorR38.0.Feit.SplitDOriginalGraphFactorR38.selected_graph_transport" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SplitDOriginalGraphFactorR38.graph_factor_extension
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalGraphFactorR38 `Feit.SplitDOriginalGraphFactorR38.original_graph_preimage
  unless declaration.toString == "_private.Feit.SplitDOriginalGraphFactorR38.0.Feit.SplitDOriginalGraphFactorR38.original_graph_preimage" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SplitDOriginalGraphFactorR38.graph_factor_extension
  unless declaration.toString == "Feit.SplitDOriginalGraphFactorR38.graph_factor_extension" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalGraphFactorR38 `Feit.SplitDOriginalGraphFactorR38.original_graph_preimage
  unless declaration.toString == "_private.Feit.SplitDOriginalGraphFactorR38.0.Feit.SplitDOriginalGraphFactorR38.original_graph_preimage" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SplitDOriginalGraphFactorR38 `Feit.SplitDOriginalGraphFactorR38.selected_graph_transport
  unless declaration.toString == "_private.Feit.SplitDOriginalGraphFactorR38.0.Feit.SplitDOriginalGraphFactorR38.selected_graph_transport" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.SplitDOriginalGraphFactorR38.graph_factor_extension
feit_assert_module_axioms Feit.SplitDOriginalGraphFactorR38
