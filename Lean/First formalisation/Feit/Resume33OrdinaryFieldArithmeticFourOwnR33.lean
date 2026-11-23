import Feit.AxiomGate
import Feit.OrdinaryFieldLocalGlobalUpperR32
import Feit.OrdinaryFieldCarterIntegralLocalR33
import Feit.OrdinaryFieldCarterGlobalR33
import Feit.OrdinaryFieldOriginalBaseExplicitR33

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.local_returns_of_hc
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.local_returns_of_hc" do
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
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.places_above_prime_finite
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.places_above_prime_finite" do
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
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.exists_returns
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.exists_returns" do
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
  let declaration := `Feit.OrdinaryFieldCarterIntegralLocalR33.exists_local
  unless declaration.toString == "Feit.OrdinaryFieldCarterIntegralLocalR33.exists_local" do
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
  let declaration := `Feit.OrdinaryFieldCarterGlobalR33.exists_nontoral_global
  unless declaration.toString == "Feit.OrdinaryFieldCarterGlobalR33.exists_nontoral_global" do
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
  let declaration := `Feit.OrdinaryFieldCarterGlobalR33.exists_toral_global
  unless declaration.toString == "Feit.OrdinaryFieldCarterGlobalR33.exists_toral_global" do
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
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.closureCharZero
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.closureCharZero" do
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
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.fieldCase
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.fieldCase" do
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
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.finiteAmbient
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.finiteAmbient" do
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
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.coefficientField
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.coefficientField" do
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
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.baseField
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.baseField" do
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
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.Places
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.Places" do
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
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.Models
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.Models" do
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
  let declaration := `Feit.OrdinaryFieldLocalGlobalUpperR32.modelCharZero
  unless declaration.toString == "Feit.OrdinaryFieldLocalGlobalUpperR32.modelCharZero" do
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
  for moduleName in #[`Feit.OrdinaryFieldLocalGlobalUpperR32, `Feit.OrdinaryFieldCarterIntegralLocalR33, `Feit.OrdinaryFieldCarterGlobalR33, `Feit.OrdinaryFieldOriginalBaseExplicitR33] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldLocalGlobalUpperR32.local_returns_of_hc
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldLocalGlobalUpperR32.places_above_prime_finite
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldLocalGlobalUpperR32.exists_returns
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldCarterIntegralLocalR33.exists_local
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldCarterGlobalR33.exists_nontoral_global
feit_assert_no_direct_conclusion_hypothesis Feit.OrdinaryFieldCarterGlobalR33.exists_toral_global
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.local_returns_of_hc
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.places_above_prime_finite
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.exists_returns
feit_assert_only_standard_axioms Feit.OrdinaryFieldCarterIntegralLocalR33.exists_local
feit_assert_only_standard_axioms Feit.OrdinaryFieldCarterGlobalR33.exists_nontoral_global
feit_assert_only_standard_axioms Feit.OrdinaryFieldCarterGlobalR33.exists_toral_global
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.closureCharZero
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.fieldCase
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.finiteAmbient
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.coefficientField
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.baseField
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.Places
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.Models
feit_assert_only_standard_axioms Feit.OrdinaryFieldLocalGlobalUpperR32.modelCharZero
feit_assert_module_axioms Feit.OrdinaryFieldLocalGlobalUpperR32
feit_assert_module_axioms Feit.OrdinaryFieldCarterIntegralLocalR33
feit_assert_module_axioms Feit.OrdinaryFieldCarterGlobalR33
feit_assert_module_axioms Feit.OrdinaryFieldOriginalBaseExplicitR33
