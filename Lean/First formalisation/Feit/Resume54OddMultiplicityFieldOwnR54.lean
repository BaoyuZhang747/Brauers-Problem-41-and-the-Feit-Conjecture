import Feit.AxiomGate
import Feit.OddMultiplicityFieldDeterminantR54
import Feit.OddMultiplicityFieldCorrectionR54
import Feit.OddMultiplicityFieldSourceCorrectionR54
import Feit.OddMultiplicityFieldMatchedR54

/-! First new-only audit of five K-fixed odd-multiplicity deductions.
The actual passed math parent is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddMultiplicityFieldDeterminantR54.cochain_return,
      `Feit.OddMultiplicityFieldDeterminantR54.exists_virtual_determinant_cochain,
      `Feit.OddMultiplicityFieldCorrectionR54.exists_single_correction,
      `Feit.OddMultiplicityFieldSourceCorrectionR54.exists_source_correction,
      `Feit.OddMultiplicityFieldMatchedR54.exists_matched_pair] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddMultiplicityFieldDeterminantR54
feit_assert_module_axioms Feit.OddMultiplicityFieldCorrectionR54
feit_assert_module_axioms Feit.OddMultiplicityFieldSourceCorrectionR54
feit_assert_module_axioms Feit.OddMultiplicityFieldMatchedR54
feit_assert_no_direct_conclusion_hypothesis Feit.OddMultiplicityFieldDeterminantR54.cochain_return
feit_report_type Feit.OddMultiplicityFieldDeterminantR54.cochain_return
#print Feit.OddMultiplicityFieldDeterminantR54.cochain_return
feit_assert_no_direct_conclusion_hypothesis Feit.OddMultiplicityFieldDeterminantR54.exists_virtual_determinant_cochain
feit_report_type Feit.OddMultiplicityFieldDeterminantR54.exists_virtual_determinant_cochain
#print Feit.OddMultiplicityFieldDeterminantR54.exists_virtual_determinant_cochain
feit_assert_no_direct_conclusion_hypothesis Feit.OddMultiplicityFieldCorrectionR54.exists_single_correction
feit_report_type Feit.OddMultiplicityFieldCorrectionR54.exists_single_correction
#print Feit.OddMultiplicityFieldCorrectionR54.exists_single_correction
feit_assert_no_direct_conclusion_hypothesis Feit.OddMultiplicityFieldSourceCorrectionR54.exists_source_correction
feit_report_type Feit.OddMultiplicityFieldSourceCorrectionR54.exists_source_correction
#print Feit.OddMultiplicityFieldSourceCorrectionR54.exists_source_correction
feit_assert_no_direct_conclusion_hypothesis Feit.OddMultiplicityFieldMatchedR54.exists_matched_pair
feit_report_type Feit.OddMultiplicityFieldMatchedR54.exists_matched_pair
#print Feit.OddMultiplicityFieldMatchedR54.exists_matched_pair

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddMultiplicityFieldDeterminantR54, `Feit.OddMultiplicityFieldCorrectionR54, `Feit.OddMultiplicityFieldSourceCorrectionR54, `Feit.OddMultiplicityFieldMatchedR54] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

