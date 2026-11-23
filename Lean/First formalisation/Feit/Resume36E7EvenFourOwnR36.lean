import Feit.AxiomGate
import Feit.E7IsolatedEvenLineR36
import Feit.E7IsolatedEvenToralR36
import Feit.E7SameReturnCancellationR36
import Feit.SourceE7IsolatedEvenR36

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.E7IsolatedEvenLineR36.exists_cubic_line
  unless declaration.toString == "Feit.E7IsolatedEvenLineR36.exists_cubic_line" do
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
  let declaration := `Feit.E7IsolatedEvenToralR36.original_toral_conditions
  unless declaration.toString == "Feit.E7IsolatedEvenToralR36.original_toral_conditions" do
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
  let declaration := `Feit.E7SameReturnCancellationR36.upper_fixed_of_common_return
  unless declaration.toString == "Feit.E7SameReturnCancellationR36.upper_fixed_of_common_return" do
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
  let declaration := `Feit.SourceE7IsolatedEvenR36.exists_original_even
  unless declaration.toString == "Feit.SourceE7IsolatedEvenR36.exists_original_even" do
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
  for moduleName in #[`Feit.E7IsolatedEvenLineR36, `Feit.E7IsolatedEvenToralR36, `Feit.E7SameReturnCancellationR36, `Feit.SourceE7IsolatedEvenR36] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.E7IsolatedEvenLineR36.exists_cubic_line
feit_assert_no_direct_conclusion_hypothesis Feit.E7IsolatedEvenToralR36.original_toral_conditions
feit_assert_no_direct_conclusion_hypothesis Feit.E7SameReturnCancellationR36.upper_fixed_of_common_return
feit_assert_no_direct_conclusion_hypothesis Feit.SourceE7IsolatedEvenR36.exists_original_even
run_cmd do
  let declaration := `Feit.E7IsolatedEvenLineR36.exists_cubic_line
  unless declaration.toString == "Feit.E7IsolatedEvenLineR36.exists_cubic_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7IsolatedEvenToralR36.original_toral_conditions
  unless declaration.toString == "Feit.E7IsolatedEvenToralR36.original_toral_conditions" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7SameReturnCancellationR36.upper_fixed_of_common_return
  unless declaration.toString == "Feit.E7SameReturnCancellationR36.upper_fixed_of_common_return" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceE7IsolatedEvenR36.exists_original_even
  unless declaration.toString == "Feit.SourceE7IsolatedEvenR36.exists_original_even" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
feit_assert_only_standard_axioms Feit.E7IsolatedEvenLineR36.exists_cubic_line
feit_assert_only_standard_axioms Feit.E7IsolatedEvenToralR36.original_toral_conditions
feit_assert_only_standard_axioms Feit.E7SameReturnCancellationR36.upper_fixed_of_common_return
feit_assert_only_standard_axioms Feit.SourceE7IsolatedEvenR36.exists_original_even
feit_assert_module_axioms Feit.E7IsolatedEvenLineR36
feit_assert_module_axioms Feit.E7IsolatedEvenToralR36
feit_assert_module_axioms Feit.E7SameReturnCancellationR36
feit_assert_module_axioms Feit.SourceE7IsolatedEvenR36
