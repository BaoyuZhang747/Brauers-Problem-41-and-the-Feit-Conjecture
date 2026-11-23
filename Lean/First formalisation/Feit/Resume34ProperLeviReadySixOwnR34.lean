import Feit.AxiomGate
import Feit.ExceptionalProperLeviCyclicRelationR33
import Feit.ExceptionalProperLeviSignedSelectionR33
import Feit.ExceptionalProperLeviSelectedEndpointR33
import Feit.GroupSchemeLeviReturnSeedR34
import Feit.GroupSchemeLeviOriginalNormalizationR34
import Feit.ExceptionalProperLeviNestedSelectionR34

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.ExceptionalProperLeviCyclicRelationR33.exists_matched_from_signed_contraction
  unless declaration.toString == "Feit.ExceptionalProperLeviCyclicRelationR33.exists_matched_from_signed_contraction" do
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
  let declaration := `Feit.ExceptionalProperLeviSignedSelectionR33.exists_selected_lower
  unless declaration.toString == "Feit.ExceptionalProperLeviSignedSelectionR33.exists_selected_lower" do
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
  let declaration := `Feit.ExceptionalProperLeviSelectedEndpointR33.exists_original_relation
  unless declaration.toString == "Feit.ExceptionalProperLeviSelectedEndpointR33.exists_original_relation" do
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
  let declaration := `Feit.GroupSchemeLeviReturnSeedR34.exists_return_seed
  unless declaration.toString == "Feit.GroupSchemeLeviReturnSeedR34.exists_return_seed" do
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
  let declaration := `Feit.GroupSchemeLeviOriginalNormalizationR34.exists_original_normalization
  unless declaration.toString == "Feit.GroupSchemeLeviOriginalNormalizationR34.exists_original_normalization" do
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
  let declaration := `Feit.ExceptionalProperLeviNestedSelectionR34.character_le_series
  unless declaration.toString == "Feit.ExceptionalProperLeviNestedSelectionR34.character_le_series" do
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
  let declaration := `Feit.ExceptionalProperLeviNestedSelectionR34.nested_selected_data
  unless declaration.toString == "Feit.ExceptionalProperLeviNestedSelectionR34.nested_selected_data" do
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
  let declaration := `Feit.ExceptionalProperLeviNestedSelectionR34.selected_range_stable
  unless declaration.toString == "Feit.ExceptionalProperLeviNestedSelectionR34.selected_range_stable" do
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
  for moduleName in #[`Feit.ExceptionalProperLeviCyclicRelationR33, `Feit.ExceptionalProperLeviSignedSelectionR33, `Feit.ExceptionalProperLeviSelectedEndpointR33, `Feit.GroupSchemeLeviReturnSeedR34, `Feit.GroupSchemeLeviOriginalNormalizationR34, `Feit.ExceptionalProperLeviNestedSelectionR34] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalProperLeviCyclicRelationR33.exists_matched_from_signed_contraction
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalProperLeviSignedSelectionR33.exists_selected_lower
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalProperLeviSelectedEndpointR33.exists_original_relation
feit_assert_no_direct_conclusion_hypothesis Feit.GroupSchemeLeviReturnSeedR34.exists_return_seed
feit_assert_no_direct_conclusion_hypothesis Feit.GroupSchemeLeviOriginalNormalizationR34.exists_original_normalization
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalProperLeviNestedSelectionR34.character_le_series
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalProperLeviNestedSelectionR34.nested_selected_data
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalProperLeviNestedSelectionR34.selected_range_stable
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviCyclicRelationR33.exists_matched_from_signed_contraction
  unless declaration.toString == "Feit.ExceptionalProperLeviCyclicRelationR33.exists_matched_from_signed_contraction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviSignedSelectionR33.exists_selected_lower
  unless declaration.toString == "Feit.ExceptionalProperLeviSignedSelectionR33.exists_selected_lower" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviSelectedEndpointR33.exists_original_relation
  unless declaration.toString == "Feit.ExceptionalProperLeviSelectedEndpointR33.exists_original_relation" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.GroupSchemeLeviReturnSeedR34.exists_return_seed
  unless declaration.toString == "Feit.GroupSchemeLeviReturnSeedR34.exists_return_seed" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.GroupSchemeLeviOriginalNormalizationR34.exists_original_normalization
  unless declaration.toString == "Feit.GroupSchemeLeviOriginalNormalizationR34.exists_original_normalization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviNestedSelectionR34.character_le_series
  unless declaration.toString == "Feit.ExceptionalProperLeviNestedSelectionR34.character_le_series" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviNestedSelectionR34.nested_selected_data
  unless declaration.toString == "Feit.ExceptionalProperLeviNestedSelectionR34.nested_selected_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviNestedSelectionR34.selected_range_stable
  unless declaration.toString == "Feit.ExceptionalProperLeviNestedSelectionR34.selected_range_stable" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviCyclicRelationR33.exists_matched_from_signed_contraction
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviSignedSelectionR33.exists_selected_lower
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviSelectedEndpointR33.exists_original_relation
feit_assert_only_standard_axioms Feit.GroupSchemeLeviReturnSeedR34.exists_return_seed
feit_assert_only_standard_axioms Feit.GroupSchemeLeviOriginalNormalizationR34.exists_original_normalization
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviNestedSelectionR34.character_le_series
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviNestedSelectionR34.nested_selected_data
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviNestedSelectionR34.selected_range_stable
feit_assert_module_axioms Feit.ExceptionalProperLeviCyclicRelationR33
feit_assert_module_axioms Feit.ExceptionalProperLeviSignedSelectionR33
feit_assert_module_axioms Feit.ExceptionalProperLeviSelectedEndpointR33
feit_assert_module_axioms Feit.GroupSchemeLeviReturnSeedR34
feit_assert_module_axioms Feit.GroupSchemeLeviOriginalNormalizationR34
feit_assert_module_axioms Feit.ExceptionalProperLeviNestedSelectionR34
