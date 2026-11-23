import Feit.AxiomGate
import Feit.ProperLeviFrobeniusComparisonR35
import Feit.ProperLeviOriginalInnerPartR35
import Feit.ExceptionalProperLeviOriginalGeometryR34
import Feit.ExceptionalProperLeviOriginalProofR35

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection
  unless declaration.toString == "Feit.ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection" do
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
  let declaration := `Feit.ProperLeviOriginalInnerPartR35.mem_of_inverse_conjugacy
  unless declaration.toString == "Feit.ProperLeviOriginalInnerPartR35.mem_of_inverse_conjugacy" do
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
  let declaration := `Feit.ProperLeviOriginalInnerPartR35.inner_part_contained
  unless declaration.toString == "Feit.ProperLeviOriginalInnerPartR35.inner_part_contained" do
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
  let declaration := `Feit.ExceptionalProperLeviOriginalGeometryR34.rawOriginalData_of_original_quotients
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalGeometryR34.rawOriginalData_of_original_quotients" do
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
  let declaration := `Feit.ExceptionalProperLeviOriginalConclusionR34.exists_original_relation
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalConclusionR34.exists_original_relation" do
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
  let declaration := `Feit.ExceptionalProperLeviOriginalGeometryR34.overFiniteLimits
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalGeometryR34.overFiniteLimits" do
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
  let declaration := `Feit.ExceptionalProperLeviOriginalGeometryR34.groupFiniteLimits
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalGeometryR34.groupFiniteLimits" do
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
  for moduleName in #[`Feit.ProperLeviFrobeniusComparisonR35, `Feit.ProperLeviOriginalInnerPartR35, `Feit.ExceptionalProperLeviOriginalGeometryR34, `Feit.ExceptionalProperLeviOriginalProofR35] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviOriginalInnerPartR35.mem_of_inverse_conjugacy
feit_assert_no_direct_conclusion_hypothesis Feit.ProperLeviOriginalInnerPartR35.inner_part_contained
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalProperLeviOriginalGeometryR34.rawOriginalData_of_original_quotients
feit_assert_no_direct_conclusion_hypothesis Feit.ExceptionalProperLeviOriginalConclusionR34.exists_original_relation
run_cmd do
  let declaration := `Feit.ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection
  unless declaration.toString == "Feit.ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ProperLeviOriginalInnerPartR35.mem_of_inverse_conjugacy
  unless declaration.toString == "Feit.ProperLeviOriginalInnerPartR35.mem_of_inverse_conjugacy" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ProperLeviOriginalInnerPartR35.inner_part_contained
  unless declaration.toString == "Feit.ProperLeviOriginalInnerPartR35.inner_part_contained" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviOriginalGeometryR34.rawOriginalData_of_original_quotients
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalGeometryR34.rawOriginalData_of_original_quotients" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviOriginalConclusionR34.exists_original_relation
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalConclusionR34.exists_original_relation" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviOriginalGeometryR34.overFiniteLimits
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalGeometryR34.overFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviOriginalGeometryR34.groupFiniteLimits
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalGeometryR34.groupFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.ProperLeviFrobeniusComparisonR35.comparison_from_equivariant_projection
feit_assert_only_standard_axioms Feit.ProperLeviOriginalInnerPartR35.mem_of_inverse_conjugacy
feit_assert_only_standard_axioms Feit.ProperLeviOriginalInnerPartR35.inner_part_contained
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviOriginalGeometryR34.rawOriginalData_of_original_quotients
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviOriginalConclusionR34.exists_original_relation
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviOriginalGeometryR34.overFiniteLimits
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviOriginalGeometryR34.groupFiniteLimits
feit_assert_module_axioms Feit.ProperLeviFrobeniusComparisonR35
feit_assert_module_axioms Feit.ProperLeviOriginalInnerPartR35
feit_assert_module_axioms Feit.ExceptionalProperLeviOriginalGeometryR34
feit_assert_module_axioms Feit.ExceptionalProperLeviOriginalProofR35
