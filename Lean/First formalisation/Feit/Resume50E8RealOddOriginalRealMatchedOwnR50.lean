import Feit.AxiomGate
import Feit.E8RealOddOriginalEqualRealFieldsR50
import Feit.E8RealOddOriginalOddMatchedR50

/-! First audit for equal real fields and the two fixed real extensions.
Original canonical Jordan and actual prescribed-actor applications remain
separate. Earlier return, geometry and odd-duality audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8RealOddOriginalEqualRealFieldsR50.original_equal_fields,
      `Feit.E8RealOddOriginalEqualRealFieldsR50.original_upper_real,
      `Feit.E8RealOddOriginalEqualRealFieldsR50.original_same_real_fields,
      `Feit.E8RealOddOriginalOddMatchedR50.original_odd_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalEqualRealFieldsR50
feit_assert_module_axioms Feit.E8RealOddOriginalOddMatchedR50

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8RealOddOriginalEqualRealFieldsR50,
      `Feit.E8RealOddOriginalOddMatchedR50] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName}: {declaration} kind={kind}"

feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalEqualRealFieldsR50.original_equal_fields
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalEqualRealFieldsR50.original_upper_real
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalEqualRealFieldsR50.original_same_real_fields
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalOddMatchedR50.original_odd_matched
feit_report_type Feit.E8RealOddOriginalEqualRealFieldsR50.original_equal_fields
feit_report_type Feit.E8RealOddOriginalEqualRealFieldsR50.original_upper_real
feit_report_type Feit.E8RealOddOriginalEqualRealFieldsR50.original_same_real_fields
feit_report_type Feit.E8RealOddOriginalOddMatchedR50.original_odd_matched
set_option pp.proofs true in
#print Feit.E8RealOddOriginalEqualRealFieldsR50.original_same_real_fields
set_option pp.proofs true in
#print Feit.E8RealOddOriginalOddMatchedR50.original_odd_matched
