import Feit.AxiomGate
import Feit.OddOrthogonalHCUpperR34
import Feit.OddOrthogonalOriginalConclusionR34

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.OddOrthogonalHCUpperR34.toral_from_original
  unless declaration.toString == "Feit.OddOrthogonalHCUpperR34.toral_from_original" do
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
  let declaration := `Feit.OddOrthogonalHCUpperR34.nontoral_from_original
  unless declaration.toString == "Feit.OddOrthogonalHCUpperR34.nontoral_from_original" do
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
  let declaration := `Feit.OddOrthogonalOriginalConclusionR34.toral_from_original
  unless declaration.toString == "Feit.OddOrthogonalOriginalConclusionR34.toral_from_original" do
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
  let declaration := `Feit.OddOrthogonalOriginalConclusionR34.nontoral_from_original
  unless declaration.toString == "Feit.OddOrthogonalOriginalConclusionR34.nontoral_from_original" do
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
  for moduleName in #[`Feit.OddOrthogonalHCUpperR34, `Feit.OddOrthogonalOriginalConclusionR34] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalHCUpperR34.toral_from_original
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalHCUpperR34.nontoral_from_original
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalOriginalConclusionR34.toral_from_original
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalOriginalConclusionR34.nontoral_from_original
run_cmd do
  let declaration := `Feit.OddOrthogonalOriginalConclusionR34.toral_from_original
  unless declaration.toString == "Feit.OddOrthogonalOriginalConclusionR34.toral_from_original" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.OddOrthogonalOriginalConclusionR34.nontoral_from_original
  unless declaration.toString == "Feit.OddOrthogonalOriginalConclusionR34.nontoral_from_original" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.OddOrthogonalHCUpperR34.toral_from_original
feit_assert_only_standard_axioms Feit.OddOrthogonalHCUpperR34.nontoral_from_original
feit_assert_only_standard_axioms Feit.OddOrthogonalOriginalConclusionR34.toral_from_original
feit_assert_only_standard_axioms Feit.OddOrthogonalOriginalConclusionR34.nontoral_from_original
feit_assert_module_axioms Feit.OddOrthogonalHCUpperR34
feit_assert_module_axioms Feit.OddOrthogonalOriginalConclusionR34
