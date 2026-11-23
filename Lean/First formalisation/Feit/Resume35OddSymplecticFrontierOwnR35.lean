import Feit.AxiomGate
import Feit.OddClassicalLowerExtensionR34
import Feit.OddSymplecticOriginalLowerR34
import Feit.OddSymplecticFromUpperR34
import Feit.OddSymplecticOriginalConclusionR34

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.OddClassicalLowerExtensionR34.from_norm_line
  unless declaration.toString == "Feit.OddClassicalLowerExtensionR34.from_norm_line" do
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
  let declaration := `Feit.OddSymplecticOriginalLowerR34.original_lower
  unless declaration.toString == "Feit.OddSymplecticOriginalLowerR34.original_lower" do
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
  let declaration := `Feit.OddSymplecticFromUpperR34.from_original_upper
  unless declaration.toString == "Feit.OddSymplecticFromUpperR34.from_original_upper" do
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
  let declaration := `Feit.OddSymplecticOriginalConclusionR34.toral_from_original
  unless declaration.toString == "Feit.OddSymplecticOriginalConclusionR34.toral_from_original" do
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
  let declaration := `Feit.OddSymplecticOriginalConclusionR34.nontoral_from_original
  unless declaration.toString == "Feit.OddSymplecticOriginalConclusionR34.nontoral_from_original" do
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
  for moduleName in #[`Feit.OddClassicalLowerExtensionR34, `Feit.OddSymplecticOriginalLowerR34, `Feit.OddSymplecticFromUpperR34, `Feit.OddSymplecticOriginalConclusionR34] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalLowerExtensionR34.from_norm_line
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticOriginalLowerR34.original_lower
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticFromUpperR34.from_original_upper
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticOriginalConclusionR34.toral_from_original
feit_assert_no_direct_conclusion_hypothesis Feit.OddSymplecticOriginalConclusionR34.nontoral_from_original
run_cmd do
  let declaration := `Feit.OddSymplecticOriginalConclusionR34.toral_from_original
  unless declaration.toString == "Feit.OddSymplecticOriginalConclusionR34.toral_from_original" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.OddSymplecticOriginalConclusionR34.nontoral_from_original
  unless declaration.toString == "Feit.OddSymplecticOriginalConclusionR34.nontoral_from_original" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.OddClassicalLowerExtensionR34.from_norm_line
feit_assert_only_standard_axioms Feit.OddSymplecticOriginalLowerR34.original_lower
feit_assert_only_standard_axioms Feit.OddSymplecticFromUpperR34.from_original_upper
feit_assert_only_standard_axioms Feit.OddSymplecticOriginalConclusionR34.toral_from_original
feit_assert_only_standard_axioms Feit.OddSymplecticOriginalConclusionR34.nontoral_from_original
feit_assert_module_axioms Feit.OddClassicalLowerExtensionR34
feit_assert_module_axioms Feit.OddSymplecticOriginalLowerR34
feit_assert_module_axioms Feit.OddSymplecticFromUpperR34
feit_assert_module_axioms Feit.OddSymplecticOriginalConclusionR34
