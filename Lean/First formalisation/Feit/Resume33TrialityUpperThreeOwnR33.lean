import Feit.AxiomGate
import Feit.CuspidalIntegralRecenteringR32
import Feit.CuspidalWholeCarrierLocalR33
import Feit.CuspidalWholeCarrierGlobalR33

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CuspidalIntegralRecenteringR32.scalar_recenter
  unless declaration.toString == "Feit.CuspidalIntegralRecenteringR32.scalar_recenter" do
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
  let declaration := `Feit.CuspidalIntegralRecenteringR32.input_recentered
  unless declaration.toString == "Feit.CuspidalIntegralRecenteringR32.input_recentered" do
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
  let declaration := `Feit.CuspidalIntegralRecenteringR32.root_mem
  unless declaration.toString == "Feit.CuspidalIntegralRecenteringR32.root_mem" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.top_stable
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.top_stable" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.whole_carrier
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.whole_carrier" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.sourceCharacter_apply
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.sourceCharacter_apply" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.sourceCharacter_field
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.sourceCharacter_field" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.ambientCharacter_apply
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.ambientCharacter_apply" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.ambientCharacter_closure
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.ambientCharacter_closure" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.localValues_map
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.localValues_map" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.exists_local
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.exists_local" do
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
  let declaration := `Feit.CuspidalWholeCarrierGlobalR33.exists_returns
  unless declaration.toString == "Feit.CuspidalWholeCarrierGlobalR33.exists_returns" do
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
  let declaration := `Feit.CuspidalIntegralRecenteringR32.recentered
  unless declaration.toString == "Feit.CuspidalIntegralRecenteringR32.recentered" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.wholeEquiv
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.wholeEquiv" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.sourceEquiv
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.sourceEquiv" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.sourceNormalEquiv
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.sourceNormalEquiv" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.sourceCharacter
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.sourceCharacter" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.ambientCharacter
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.ambientCharacter" do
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
  let declaration := `Feit.CuspidalWholeCarrierLocalR33.localValues
  unless declaration.toString == "Feit.CuspidalWholeCarrierLocalR33.localValues" do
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
  for moduleName in #[`Feit.CuspidalIntegralRecenteringR32, `Feit.CuspidalWholeCarrierLocalR33, `Feit.CuspidalWholeCarrierGlobalR33] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalIntegralRecenteringR32.scalar_recenter
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalIntegralRecenteringR32.input_recentered
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalIntegralRecenteringR32.root_mem
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalWholeCarrierLocalR33.top_stable
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalWholeCarrierLocalR33.whole_carrier
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalWholeCarrierLocalR33.sourceCharacter_apply
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalWholeCarrierLocalR33.sourceCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalWholeCarrierLocalR33.ambientCharacter_apply
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalWholeCarrierLocalR33.ambientCharacter_closure
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalWholeCarrierLocalR33.localValues_map
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalWholeCarrierLocalR33.exists_local
feit_assert_no_direct_conclusion_hypothesis Feit.CuspidalWholeCarrierGlobalR33.exists_returns
feit_assert_only_standard_axioms Feit.CuspidalIntegralRecenteringR32.scalar_recenter
feit_assert_only_standard_axioms Feit.CuspidalIntegralRecenteringR32.input_recentered
feit_assert_only_standard_axioms Feit.CuspidalIntegralRecenteringR32.root_mem
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.top_stable
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.whole_carrier
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.sourceCharacter_apply
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.sourceCharacter_field
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.ambientCharacter_apply
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.ambientCharacter_closure
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.localValues_map
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.exists_local
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierGlobalR33.exists_returns
feit_assert_only_standard_axioms Feit.CuspidalIntegralRecenteringR32.recentered
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.wholeEquiv
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.sourceEquiv
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.sourceNormalEquiv
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.sourceCharacter
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.ambientCharacter
feit_assert_only_standard_axioms Feit.CuspidalWholeCarrierLocalR33.localValues
feit_assert_module_axioms Feit.CuspidalIntegralRecenteringR32
feit_assert_module_axioms Feit.CuspidalWholeCarrierLocalR33
feit_assert_module_axioms Feit.CuspidalWholeCarrierGlobalR33
