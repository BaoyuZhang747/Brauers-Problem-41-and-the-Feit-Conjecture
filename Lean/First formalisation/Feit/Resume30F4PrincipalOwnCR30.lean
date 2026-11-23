import Feit.AxiomGate
import Feit.CyclicComplexFixedModelR30
import Feit.F4OriginalLowerMatchedR30
import Feit.F4OriginalStableQuadraticUpperR30
import Feit.F4OriginalPrincipalConclusionR30

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CyclicComplexFixedModelR30.exists_extension
  unless declaration.toString == "Feit.CyclicComplexFixedModelR30.exists_extension" do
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
  let declaration := `Feit.F4OriginalLowerMatchedR30.stable_matched
  unless declaration.toString == "Feit.F4OriginalLowerMatchedR30.stable_matched" do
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
  let declaration := `Feit.F4OriginalLowerMatchedR30.nonstable_matched
  unless declaration.toString == "Feit.F4OriginalLowerMatchedR30.nonstable_matched" do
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
  let declaration := `Feit.F4OriginalStableQuadraticUpperR30.exists_stable_upper
  unless declaration.toString == "Feit.F4OriginalStableQuadraticUpperR30.exists_stable_upper" do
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
  let declaration := `Feit.F4OriginalPrincipalConclusionR30.exists_original_principal_matched
  unless declaration.toString == "Feit.F4OriginalPrincipalConclusionR30.exists_original_principal_matched" do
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
  for moduleName in #[`Feit.CyclicComplexFixedModelR30, `Feit.F4OriginalLowerMatchedR30, `Feit.F4OriginalStableQuadraticUpperR30, `Feit.F4OriginalPrincipalConclusionR30] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicComplexFixedModelR30.exists_extension
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalLowerMatchedR30.stable_matched
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalLowerMatchedR30.nonstable_matched
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalStableQuadraticUpperR30.exists_stable_upper
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalPrincipalConclusionR30.exists_original_principal_matched
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalConclusionR30.exists_original_principal_matched
  unless declaration.toString == "Feit.F4OriginalPrincipalConclusionR30.exists_original_principal_matched" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalPrincipalConclusionR30.exists_original_principal_matched
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Nonempty 1 do
        throwError "Expected exact Nonempty conclusion on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      unless domain.isAppOf ``Feit.CyclotomicMatchedPairRealization do
        throwError "Expected actual matched-realization domain on {declaration}"
      withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames true).setBool `pp.notation true)) do
        logInfo m!"FEIT_NONEMPTY_DOMAIN {declaration}: {domain}"
feit_assert_only_standard_axioms Feit.CyclicComplexFixedModelR30.exists_extension
feit_assert_only_standard_axioms Feit.F4OriginalLowerMatchedR30.stable_matched
feit_assert_only_standard_axioms Feit.F4OriginalLowerMatchedR30.nonstable_matched
feit_assert_only_standard_axioms Feit.F4OriginalStableQuadraticUpperR30.exists_stable_upper
feit_assert_only_standard_axioms Feit.F4OriginalPrincipalConclusionR30.exists_original_principal_matched
feit_assert_module_axioms Feit.CyclicComplexFixedModelR30
feit_assert_module_axioms Feit.F4OriginalLowerMatchedR30
feit_assert_module_axioms Feit.F4OriginalStableQuadraticUpperR30
feit_assert_module_axioms Feit.F4OriginalPrincipalConclusionR30
