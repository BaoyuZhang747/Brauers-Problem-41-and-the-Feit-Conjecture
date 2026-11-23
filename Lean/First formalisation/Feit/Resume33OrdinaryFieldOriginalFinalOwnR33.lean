import Feit.AxiomGate
import Feit.OrdinaryFieldOriginalConclusionR33

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.OrdinaryFieldOriginalConclusionR33.prime_subsystem_order_twelve
  unless declaration.toString == "Feit.OrdinaryFieldOriginalConclusionR33.prime_subsystem_order_twelve" do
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
  let declaration := `Feit.OrdinaryFieldOriginalConclusionR33.toral_original_conclusion
  unless declaration.toString == "Feit.OrdinaryFieldOriginalConclusionR33.toral_original_conclusion" do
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
  let declaration := `Feit.OrdinaryFieldOriginalConclusionR33.nontoral_original_conclusion
  unless declaration.toString == "Feit.OrdinaryFieldOriginalConclusionR33.nontoral_original_conclusion" do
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
  let declaration := `Feit.OrdinaryFieldOriginalConclusionR33.toral_original_from_uniform
  unless declaration.toString == "Feit.OrdinaryFieldOriginalConclusionR33.toral_original_from_uniform" do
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
  let declaration := `Feit.OrdinaryFieldOriginalConclusionR33.nontoral_original_from_uniform
  unless declaration.toString == "Feit.OrdinaryFieldOriginalConclusionR33.nontoral_original_from_uniform" do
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
  let declaration := `Feit.OrdinaryFieldOriginalConclusionR33.PrimeSubsystemInput
  unless declaration.toString == "Feit.OrdinaryFieldOriginalConclusionR33.PrimeSubsystemInput" do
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
  let declaration := `Feit.OrdinaryFieldOriginalConclusionR33.literalFieldAction
  unless declaration.toString == "Feit.OrdinaryFieldOriginalConclusionR33.literalFieldAction" do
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
  let declaration := `Feit.OrdinaryFieldOriginalConclusionR33.originalModels
  unless declaration.toString == "Feit.OrdinaryFieldOriginalConclusionR33.originalModels" do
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
  for moduleName in #[`Feit.OrdinaryFieldOriginalConclusionR33] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldOriginalConclusionR33.prime_subsystem_order_twelve
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldOriginalConclusionR33.toral_original_conclusion
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldOriginalConclusionR33.nontoral_original_conclusion
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldOriginalConclusionR33.toral_original_from_uniform
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldOriginalConclusionR33.nontoral_original_from_uniform
run_cmd do
  let declaration := `Feit.OrdinaryFieldOriginalConclusionR33.toral_original_from_uniform
  unless declaration.toString == "Feit.OrdinaryFieldOriginalConclusionR33.toral_original_from_uniform" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.OrdinaryFieldOriginalConclusionR33.nontoral_original_from_uniform
  unless declaration.toString == "Feit.OrdinaryFieldOriginalConclusionR33.nontoral_original_from_uniform" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OrdinaryFieldOriginalConclusionR33.PrimeSubsystemInput"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.OrdinaryFieldOriginalConclusionR33.PrimeSubsystemInput
run_cmd do
  logInfo "FEIT_BODY_END Feit.OrdinaryFieldOriginalConclusionR33.PrimeSubsystemInput"
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalConclusionR33.prime_subsystem_order_twelve
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalConclusionR33.toral_original_conclusion
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalConclusionR33.nontoral_original_conclusion
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalConclusionR33.toral_original_from_uniform
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalConclusionR33.nontoral_original_from_uniform
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalConclusionR33.PrimeSubsystemInput
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalConclusionR33.literalFieldAction
feit_assert_only_standard_axioms Feit.OrdinaryFieldOriginalConclusionR33.originalModels
feit_assert_module_axioms Feit.OrdinaryFieldOriginalConclusionR33
