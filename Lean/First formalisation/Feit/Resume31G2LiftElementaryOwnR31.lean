import Feit.AxiomGate
import Feit.CyclicLiftInvariantExtensionR31
import Feit.G2SplitCubicConditionsR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CyclicLiftInvariantExtensionR31.quotient_generator
  unless declaration.toString == "Feit.CyclicLiftInvariantExtensionR31.quotient_generator" do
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
  let declaration := `Feit.CyclicLiftInvariantExtensionR31.lower_character_invariant
  unless declaration.toString == "Feit.CyclicLiftInvariantExtensionR31.lower_character_invariant" do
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
  let declaration := `Feit.CyclicLiftInvariantExtensionR31.exists_representation
  unless declaration.toString == "Feit.CyclicLiftInvariantExtensionR31.exists_representation" do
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
  let declaration := `Feit.G2SplitCubicConditionsR31.even_and_square_of_split_mod_three
  unless declaration.toString == "Feit.G2SplitCubicConditionsR31.even_and_square_of_split_mod_three" do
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
  let declaration := `Feit.G2SplitCubicConditionsR31.power_mem_of_even
  unless declaration.toString == "Feit.G2SplitCubicConditionsR31.power_mem_of_even" do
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
  let declaration := `Feit.G2SplitCubicConditionsR31.linear_field_eq_cyclotomic_three
  unless declaration.toString == "Feit.G2SplitCubicConditionsR31.linear_field_eq_cyclotomic_three" do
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
  let declaration := `Feit.G2SplitCubicConditionsR31.a2_rational_conditions
  unless declaration.toString == "Feit.G2SplitCubicConditionsR31.a2_rational_conditions" do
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
  for moduleName in #[`Feit.CyclicLiftInvariantExtensionR31, `Feit.G2SplitCubicConditionsR31] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftInvariantExtensionR31.quotient_generator
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftInvariantExtensionR31.lower_character_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLiftInvariantExtensionR31.exists_representation
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitCubicConditionsR31.even_and_square_of_split_mod_three
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitCubicConditionsR31.power_mem_of_even
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitCubicConditionsR31.linear_field_eq_cyclotomic_three
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitCubicConditionsR31.a2_rational_conditions
feit_assert_only_standard_axioms Feit.CyclicLiftInvariantExtensionR31.quotient_generator
feit_assert_only_standard_axioms Feit.CyclicLiftInvariantExtensionR31.lower_character_invariant
feit_assert_only_standard_axioms Feit.CyclicLiftInvariantExtensionR31.exists_representation
feit_assert_only_standard_axioms Feit.G2SplitCubicConditionsR31.even_and_square_of_split_mod_three
feit_assert_only_standard_axioms Feit.G2SplitCubicConditionsR31.power_mem_of_even
feit_assert_only_standard_axioms Feit.G2SplitCubicConditionsR31.linear_field_eq_cyclotomic_three
feit_assert_only_standard_axioms Feit.G2SplitCubicConditionsR31.a2_rational_conditions
feit_assert_module_axioms Feit.CyclicLiftInvariantExtensionR31
feit_assert_module_axioms Feit.G2SplitCubicConditionsR31
