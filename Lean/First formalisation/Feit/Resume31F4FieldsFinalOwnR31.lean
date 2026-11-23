import Feit.AxiomGate
import Feit.F4MiddleLeviRationalFieldsR31
import Feit.F4MiddleLeviOriginalConclusionR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.F4MiddleLeviRationalFieldsR31.field_eq_bot
  unless declaration.toString == "Feit.F4MiddleLeviRationalFieldsR31.field_eq_bot" do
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
  let declaration := `Feit.F4MiddleLeviRationalFieldsR31.original_fields_eq_bot
  unless declaration.toString == "Feit.F4MiddleLeviRationalFieldsR31.original_fields_eq_bot" do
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
  let declaration := `Feit.F4MiddleLeviOriginalConclusionR31.exists_original_exchanged_realizations
  unless declaration.toString == "Feit.F4MiddleLeviOriginalConclusionR31.exists_original_exchanged_realizations" do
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
  for moduleName in #[`Feit.F4MiddleLeviRationalFieldsR31, `Feit.F4MiddleLeviOriginalConclusionR31] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalFieldsR31.field_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalFieldsR31.original_fields_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviOriginalConclusionR31.exists_original_exchanged_realizations
run_cmd do
  let declaration := `Feit.F4MiddleLeviOriginalConclusionR31.exists_original_exchanged_realizations
  unless declaration.toString == "Feit.F4MiddleLeviOriginalConclusionR31.exists_original_exchanged_realizations" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalFieldsR31.field_eq_bot
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalFieldsR31.original_fields_eq_bot
feit_assert_only_standard_axioms Feit.F4MiddleLeviOriginalConclusionR31.exists_original_exchanged_realizations
feit_assert_module_axioms Feit.F4MiddleLeviRationalFieldsR31
feit_assert_module_axioms Feit.F4MiddleLeviOriginalConclusionR31
