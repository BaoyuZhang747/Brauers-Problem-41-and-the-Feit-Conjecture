import Feit.AxiomGate
import Feit.F4MiddleLeviConstituentActionR31
import Feit.CyclicLeviInvariantExtensionR31
import Feit.F4MiddleLeviRationalFullR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.F4MiddleLeviConstituentActionR31.exists_original_characters
  unless declaration.toString == "Feit.F4MiddleLeviConstituentActionR31.exists_original_characters" do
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
  let declaration := `Feit.CyclicLeviInvariantExtensionR31.lower_character_invariant
  unless declaration.toString == "Feit.CyclicLeviInvariantExtensionR31.lower_character_invariant" do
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
  let declaration := `Feit.CyclicLeviInvariantExtensionR31.exists_representation
  unless declaration.toString == "Feit.CyclicLeviInvariantExtensionR31.exists_representation" do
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
  let declaration := `Feit.CyclicLeviInvariantExtensionR31.exists_square_representation
  unless declaration.toString == "Feit.CyclicLeviInvariantExtensionR31.exists_square_representation" do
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
  let declaration := `Feit.F4MiddleLeviRationalFullR31.exists_full_equiv
  unless declaration.toString == "Feit.F4MiddleLeviRationalFullR31.exists_full_equiv" do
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
  let declaration := `Feit.F4MiddleLeviRationalFullR31.exists_original_full_equiv
  unless declaration.toString == "Feit.F4MiddleLeviRationalFullR31.exists_original_full_equiv" do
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
  for moduleName in #[`Feit.F4MiddleLeviConstituentActionR31, `Feit.CyclicLeviInvariantExtensionR31, `Feit.F4MiddleLeviRationalFullR31] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviConstituentActionR31.exists_original_characters
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviInvariantExtensionR31.lower_character_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviInvariantExtensionR31.exists_representation
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicLeviInvariantExtensionR31.exists_square_representation
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalFullR31.exists_full_equiv
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalFullR31.exists_original_full_equiv
feit_assert_only_standard_axioms Feit.F4MiddleLeviConstituentActionR31.exists_original_characters
feit_assert_only_standard_axioms Feit.CyclicLeviInvariantExtensionR31.lower_character_invariant
feit_assert_only_standard_axioms Feit.CyclicLeviInvariantExtensionR31.exists_representation
feit_assert_only_standard_axioms Feit.CyclicLeviInvariantExtensionR31.exists_square_representation
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalFullR31.exists_full_equiv
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalFullR31.exists_original_full_equiv
feit_assert_module_axioms Feit.F4MiddleLeviConstituentActionR31
feit_assert_module_axioms Feit.CyclicLeviInvariantExtensionR31
feit_assert_module_axioms Feit.F4MiddleLeviRationalFullR31
