import Feit.AxiomGate
import Feit.F4IsolatedUnequalLabelInertiaR34

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.F4IsolatedUnequalLabelInertiaR34.label_census
  unless declaration.toString == "Feit.F4IsolatedUnequalLabelInertiaR34.label_census" do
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
  let declaration := `Feit.F4IsolatedUnequalLabelInertiaR34.original_character_census
  unless declaration.toString == "Feit.F4IsolatedUnequalLabelInertiaR34.original_character_census" do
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
  let declaration := `Feit.F4IsolatedUnequalLabelInertiaR34.ordinary_field_invariant
  unless declaration.toString == "Feit.F4IsolatedUnequalLabelInertiaR34.ordinary_field_invariant" do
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
  let declaration := `Feit.F4IsolatedUnequalLabelInertiaR34.unequal_not_generator
  unless declaration.toString == "Feit.F4IsolatedUnequalLabelInertiaR34.unequal_not_generator" do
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
  let declaration := `Feit.F4IsolatedUnequalLabelInertiaR34.unequal_stabilizer_and_action_image
  unless declaration.toString == "Feit.F4IsolatedUnequalLabelInertiaR34.unequal_stabilizer_and_action_image" do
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
  for moduleName in #[`Feit.F4IsolatedUnequalLabelInertiaR34] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedUnequalLabelInertiaR34.label_census
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedUnequalLabelInertiaR34.original_character_census
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedUnequalLabelInertiaR34.ordinary_field_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedUnequalLabelInertiaR34.unequal_not_generator
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedUnequalLabelInertiaR34.unequal_stabilizer_and_action_image
run_cmd do
  let declaration := `Feit.F4IsolatedUnequalLabelInertiaR34.unequal_stabilizer_and_action_image
  unless declaration.toString == "Feit.F4IsolatedUnequalLabelInertiaR34.unequal_stabilizer_and_action_image" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.F4IsolatedUnequalLabelInertiaR34.label_census
feit_assert_only_standard_axioms Feit.F4IsolatedUnequalLabelInertiaR34.original_character_census
feit_assert_only_standard_axioms Feit.F4IsolatedUnequalLabelInertiaR34.ordinary_field_invariant
feit_assert_only_standard_axioms Feit.F4IsolatedUnequalLabelInertiaR34.unequal_not_generator
feit_assert_only_standard_axioms Feit.F4IsolatedUnequalLabelInertiaR34.unequal_stabilizer_and_action_image
feit_assert_module_axioms Feit.F4IsolatedUnequalLabelInertiaR34
