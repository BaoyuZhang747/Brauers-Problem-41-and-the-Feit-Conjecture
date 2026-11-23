import Feit.AxiomGate
import Feit.UniverseCharacterSumR31
import Feit.CanonicalCharacterIsotypicInputR31
import Feit.CanonicalIsotypicCharacterSumR31
import Feit.CarterConnectedCentreTotalPairR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.UniverseCharacterSumR31.character_sum_of_moduleEquiv
  unless declaration.toString == "Feit.UniverseCharacterSumR31.character_sum_of_moduleEquiv" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.CanonicalIsotypicCharacterSumR31 `Feit.CanonicalIsotypicCharacterSumR31.exists_sum_equiv
  unless declaration.toString == "_private.Feit.CanonicalIsotypicCharacterSumR31.0.Feit.CanonicalIsotypicCharacterSumR31.exists_sum_equiv" do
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
  let declaration := `Feit.CanonicalIsotypicCharacterSumR31.character_sum_of_component_equiv
  unless declaration.toString == "Feit.CanonicalIsotypicCharacterSumR31.character_sum_of_component_equiv" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreTotalPairR31 `Feit.CarterConnectedCentreTotalPairR31.normal_character
  unless declaration.toString == "_private.Feit.CarterConnectedCentreTotalPairR31.0.Feit.CarterConnectedCentreTotalPairR31.normal_character" do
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
  let declaration := `Feit.CarterConnectedCentreTotalPairR31.total_pair
  unless declaration.toString == "Feit.CarterConnectedCentreTotalPairR31.total_pair" do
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
  let declaration := `Feit.CanonicalCharacterIsotypicInputR31.Input
  unless declaration.toString == "Feit.CanonicalCharacterIsotypicInputR31.Input" do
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
  for moduleName in #[`Feit.UniverseCharacterSumR31, `Feit.CanonicalCharacterIsotypicInputR31, `Feit.CanonicalIsotypicCharacterSumR31, `Feit.CarterConnectedCentreTotalPairR31] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.UniverseCharacterSumR31.character_sum_of_moduleEquiv
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CanonicalIsotypicCharacterSumR31 `Feit.CanonicalIsotypicCharacterSumR31.exists_sum_equiv
  unless declaration.toString == "_private.Feit.CanonicalIsotypicCharacterSumR31.0.Feit.CanonicalIsotypicCharacterSumR31.exists_sum_equiv" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CanonicalIsotypicCharacterSumR31.character_sum_of_component_equiv
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreTotalPairR31 `Feit.CarterConnectedCentreTotalPairR31.normal_character
  unless declaration.toString == "_private.Feit.CarterConnectedCentreTotalPairR31.0.Feit.CarterConnectedCentreTotalPairR31.normal_character" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CarterConnectedCentreTotalPairR31.total_pair
run_cmd do
  let declaration := `Feit.CarterConnectedCentreTotalPairR31.total_pair
  unless declaration.toString == "Feit.CarterConnectedCentreTotalPairR31.total_pair" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CanonicalCharacterIsotypicInputR31.Input"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.CanonicalCharacterIsotypicInputR31.Input
run_cmd do
  logInfo "FEIT_BODY_END Feit.CanonicalCharacterIsotypicInputR31.Input"
feit_assert_only_standard_axioms Feit.UniverseCharacterSumR31.character_sum_of_moduleEquiv
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CanonicalIsotypicCharacterSumR31 `Feit.CanonicalIsotypicCharacterSumR31.exists_sum_equiv
  unless declaration.toString == "_private.Feit.CanonicalIsotypicCharacterSumR31.0.Feit.CanonicalIsotypicCharacterSumR31.exists_sum_equiv" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CanonicalIsotypicCharacterSumR31.character_sum_of_component_equiv
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CarterConnectedCentreTotalPairR31 `Feit.CarterConnectedCentreTotalPairR31.normal_character
  unless declaration.toString == "_private.Feit.CarterConnectedCentreTotalPairR31.0.Feit.CarterConnectedCentreTotalPairR31.normal_character" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CarterConnectedCentreTotalPairR31.total_pair
feit_assert_only_standard_axioms Feit.CanonicalCharacterIsotypicInputR31.Input
feit_assert_module_axioms Feit.UniverseCharacterSumR31
feit_assert_module_axioms Feit.CanonicalCharacterIsotypicInputR31
feit_assert_module_axioms Feit.CanonicalIsotypicCharacterSumR31
feit_assert_module_axioms Feit.CarterConnectedCentreTotalPairR31
