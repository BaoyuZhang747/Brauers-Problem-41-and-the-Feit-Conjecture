import Feit.AxiomGate
import Feit.OddOrthogonalLowerGeometryR34
import Feit.OddOrthogonalLowerExtensionR34
import Feit.OddOrthogonalOriginalLowerR34
import Feit.OddClassicalSpinMatchingR34
import Feit.OddOrthogonalFromUpperR34

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OddOrthogonalLowerGeometryR34 `Feit.OddOrthogonalLowerGeometryR34.join_abelian
  unless declaration.toString == "_private.Feit.OddOrthogonalLowerGeometryR34.0.Feit.OddOrthogonalLowerGeometryR34.join_abelian" do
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
  let declaration := `Feit.OddOrthogonalLowerGeometryR34.carrier_abelian
  unless declaration.toString == "Feit.OddOrthogonalLowerGeometryR34.carrier_abelian" do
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
  let declaration := `Feit.OddOrthogonalLowerGeometryR34.rotation_centralizes
  unless declaration.toString == "Feit.OddOrthogonalLowerGeometryR34.rotation_centralizes" do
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
  let declaration := `Feit.OddOrthogonalLowerGeometryR34.original_geometry
  unless declaration.toString == "Feit.OddOrthogonalLowerGeometryR34.original_geometry" do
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
  let declaration := `Feit.OddOrthogonalLowerGeometryR34.proper_lower
  unless declaration.toString == "Feit.OddOrthogonalLowerGeometryR34.proper_lower" do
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
  let declaration := `Feit.OddOrthogonalLowerExtensionR34.from_norm_line
  unless declaration.toString == "Feit.OddOrthogonalLowerExtensionR34.from_norm_line" do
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
  let declaration := `Feit.OddOrthogonalOriginalLowerR34.original_lower
  unless declaration.toString == "Feit.OddOrthogonalOriginalLowerR34.original_lower" do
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
  let declaration := `Feit.OddClassicalSpinMatchingR34.linear_restriction_irreducible
  unless declaration.toString == "Feit.OddClassicalSpinMatchingR34.linear_restriction_irreducible" do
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
  let declaration := `Feit.OddClassicalSpinMatchingR34.linear_restriction_field
  unless declaration.toString == "Feit.OddClassicalSpinMatchingR34.linear_restriction_field" do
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
  let declaration := `Feit.OddClassicalSpinMatchingR34.exists_original_pair
  unless declaration.toString == "Feit.OddClassicalSpinMatchingR34.exists_original_pair" do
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
  let declaration := `Feit.OddOrthogonalFromUpperR34.from_original_upper
  unless declaration.toString == "Feit.OddOrthogonalFromUpperR34.from_original_upper" do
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
  for moduleName in #[`Feit.OddOrthogonalLowerGeometryR34, `Feit.OddOrthogonalLowerExtensionR34, `Feit.OddOrthogonalOriginalLowerR34, `Feit.OddClassicalSpinMatchingR34, `Feit.OddOrthogonalFromUpperR34] do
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
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OddOrthogonalLowerGeometryR34 `Feit.OddOrthogonalLowerGeometryR34.join_abelian
  unless declaration.toString == "_private.Feit.OddOrthogonalLowerGeometryR34.0.Feit.OddOrthogonalLowerGeometryR34.join_abelian" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalLowerGeometryR34.carrier_abelian
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalLowerGeometryR34.rotation_centralizes
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalLowerGeometryR34.original_geometry
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalLowerGeometryR34.proper_lower
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalLowerExtensionR34.from_norm_line
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalOriginalLowerR34.original_lower
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalSpinMatchingR34.linear_restriction_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalSpinMatchingR34.linear_restriction_field
feit_assert_no_direct_conclusion_hypothesis Feit.OddClassicalSpinMatchingR34.exists_original_pair
feit_assert_no_direct_conclusion_hypothesis Feit.OddOrthogonalFromUpperR34.from_original_upper
run_cmd do
  let declaration := `Feit.OddOrthogonalOriginalLowerR34.original_lower
  unless declaration.toString == "Feit.OddOrthogonalOriginalLowerR34.original_lower" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.OddOrthogonalLowerGeometryR34 `Feit.OddOrthogonalLowerGeometryR34.join_abelian
  unless declaration.toString == "_private.Feit.OddOrthogonalLowerGeometryR34.0.Feit.OddOrthogonalLowerGeometryR34.join_abelian" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.OddOrthogonalLowerGeometryR34.carrier_abelian
feit_assert_only_standard_axioms Feit.OddOrthogonalLowerGeometryR34.rotation_centralizes
feit_assert_only_standard_axioms Feit.OddOrthogonalLowerGeometryR34.original_geometry
feit_assert_only_standard_axioms Feit.OddOrthogonalLowerGeometryR34.proper_lower
feit_assert_only_standard_axioms Feit.OddOrthogonalLowerExtensionR34.from_norm_line
feit_assert_only_standard_axioms Feit.OddOrthogonalOriginalLowerR34.original_lower
feit_assert_only_standard_axioms Feit.OddClassicalSpinMatchingR34.linear_restriction_irreducible
feit_assert_only_standard_axioms Feit.OddClassicalSpinMatchingR34.linear_restriction_field
feit_assert_only_standard_axioms Feit.OddClassicalSpinMatchingR34.exists_original_pair
feit_assert_only_standard_axioms Feit.OddOrthogonalFromUpperR34.from_original_upper
feit_assert_module_axioms Feit.OddOrthogonalLowerGeometryR34
feit_assert_module_axioms Feit.OddOrthogonalLowerExtensionR34
feit_assert_module_axioms Feit.OddOrthogonalOriginalLowerR34
feit_assert_module_axioms Feit.OddClassicalSpinMatchingR34
feit_assert_module_axioms Feit.OddOrthogonalFromUpperR34
