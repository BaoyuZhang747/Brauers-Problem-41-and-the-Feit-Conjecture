import Feit.AxiomGate
import Feit.SmallUnitaryNativeCyclicFieldsR27
import Feit.SmallUnitaryPrescribedScalarCompatibilityR27

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.SmallUnitaryNativeCyclicFieldsR27.fields_of_primitive_double
  unless declaration.toString == "Feit.SmallUnitaryNativeCyclicFieldsR27.fields_of_primitive_double" do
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
  let declaration := `Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_eight
  unless declaration.toString == "Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_eight" do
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
  let declaration := `Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_twenty
  unless declaration.toString == "Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_twenty" do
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
  let declaration := `Feit.SmallUnitaryPrescribedScalarCompatibilityR27.power_compatibility_of_faithful_two_centralizer
  unless declaration.toString == "Feit.SmallUnitaryPrescribedScalarCompatibilityR27.power_compatibility_of_faithful_two_centralizer" do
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
  for moduleName in #[`Feit.SmallUnitaryNativeCyclicFieldsR27, `Feit.SmallUnitaryPrescribedScalarCompatibilityR27] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.SmallUnitaryNativeCyclicFieldsR27.fields_of_primitive_double
feit_assert_no_direct_conclusion_hypothesis Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_eight
feit_assert_no_direct_conclusion_hypothesis Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_twenty
feit_assert_no_direct_conclusion_hypothesis Feit.SmallUnitaryPrescribedScalarCompatibilityR27.power_compatibility_of_faithful_two_centralizer
run_cmd do
  let declaration := `Feit.SmallUnitaryNativeCyclicFieldsR27.fields_of_primitive_double
  unless declaration.toString == "Feit.SmallUnitaryNativeCyclicFieldsR27.fields_of_primitive_double" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_eight
  unless declaration.toString == "Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_eight" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_twenty
  unless declaration.toString == "Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_twenty" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SmallUnitaryPrescribedScalarCompatibilityR27.power_compatibility_of_faithful_two_centralizer
  unless declaration.toString == "Feit.SmallUnitaryPrescribedScalarCompatibilityR27.power_compatibility_of_faithful_two_centralizer" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
feit_assert_only_standard_axioms Feit.SmallUnitaryNativeCyclicFieldsR27.fields_of_primitive_double
feit_assert_only_standard_axioms Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_eight
feit_assert_only_standard_axioms Feit.SmallUnitaryNativeCyclicFieldsR27.pair_field_of_order_twenty
feit_assert_only_standard_axioms Feit.SmallUnitaryPrescribedScalarCompatibilityR27.power_compatibility_of_faithful_two_centralizer
feit_assert_module_axioms Feit.SmallUnitaryNativeCyclicFieldsR27
feit_assert_module_axioms Feit.SmallUnitaryPrescribedScalarCompatibilityR27
