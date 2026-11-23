import Feit.AxiomGate
import Feit.E7A1D6OriginalPositiveFamilyR58

/-! Focused first-own: same original positive family and three-root index. Actual root/rank-one applicability remains explicit. New declarations only. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7A1D6OriginalPositiveFamilyR58.canonicalVector, `Feit.E7A1D6OriginalPositiveFamilyR58.positiveCandidates, `Feit.E7A1D6OriginalPositiveFamilyR58.canonicalFamily, `Feit.E7A1D6OriginalPositiveFamilyR58.selected_eq_canonical, `Feit.E7A1D6OriginalPositiveFamilyR58.exists_index, `Feit.E7A1D6OriginalPositiveFamilyR58.original_index] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7A1D6OriginalPositiveFamilyR58
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalPositiveFamilyR58.selected_eq_canonical
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalPositiveFamilyR58.exists_index
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalPositiveFamilyR58.original_index

feit_report_type Feit.E7A1D6OriginalPositiveFamilyR58.canonicalVector
#print Feit.E7A1D6OriginalPositiveFamilyR58.canonicalVector
feit_report_type Feit.E7A1D6OriginalPositiveFamilyR58.positiveCandidates
#print Feit.E7A1D6OriginalPositiveFamilyR58.positiveCandidates
feit_report_type Feit.E7A1D6OriginalPositiveFamilyR58.canonicalFamily
#print Feit.E7A1D6OriginalPositiveFamilyR58.canonicalFamily
feit_report_type Feit.E7A1D6OriginalPositiveFamilyR58.selected_eq_canonical
#print Feit.E7A1D6OriginalPositiveFamilyR58.selected_eq_canonical
feit_report_type Feit.E7A1D6OriginalPositiveFamilyR58.exists_index
#print Feit.E7A1D6OriginalPositiveFamilyR58.exists_index
feit_report_type Feit.E7A1D6OriginalPositiveFamilyR58.original_index
#print Feit.E7A1D6OriginalPositiveFamilyR58.original_index

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7A1D6OriginalPositiveFamilyR58] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains a placeholder: {declaration}"
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
