import Feit.AxiomGate
import Feit.HigherBPairedOriginalMatchingR54
import Feit.HigherBPairedOddFieldMatchingR54

/-! First new-only audit of the original higher-B even-field join.
Six stored declarations, five theorem controls and both generated inventories;
original interpretation premises and printed term limits remain explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.HigherBPairedOriginalMatchingR54.scalar_from_original_center,
      `Feit.HigherBPairedOriginalMatchingR54.ambientProduct,
      `Feit.HigherBPairedOriginalMatchingR54.ambientProduct_proper,
      `Feit.HigherBPairedOriginalMatchingR54.centralizes_ambientProduct,
      `Feit.HigherBPairedOriginalMatchingR54.exists_original_even_pair,
      `Feit.HigherBPairedOddFieldMatchingR54.exists_original_odd_field_pair] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBPairedOriginalMatchingR54
feit_assert_module_axioms Feit.HigherBPairedOddFieldMatchingR54
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedOriginalMatchingR54.scalar_from_original_center
feit_report_type Feit.HigherBPairedOriginalMatchingR54.scalar_from_original_center
#print Feit.HigherBPairedOriginalMatchingR54.scalar_from_original_center
feit_report_type Feit.HigherBPairedOriginalMatchingR54.ambientProduct
#print Feit.HigherBPairedOriginalMatchingR54.ambientProduct
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedOriginalMatchingR54.ambientProduct_proper
feit_report_type Feit.HigherBPairedOriginalMatchingR54.ambientProduct_proper
#print Feit.HigherBPairedOriginalMatchingR54.ambientProduct_proper
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedOriginalMatchingR54.centralizes_ambientProduct
feit_report_type Feit.HigherBPairedOriginalMatchingR54.centralizes_ambientProduct
#print Feit.HigherBPairedOriginalMatchingR54.centralizes_ambientProduct
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedOriginalMatchingR54.exists_original_even_pair
feit_report_type Feit.HigherBPairedOriginalMatchingR54.exists_original_even_pair
#print Feit.HigherBPairedOriginalMatchingR54.exists_original_even_pair

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedOddFieldMatchingR54.exists_original_odd_field_pair
feit_report_type Feit.HigherBPairedOddFieldMatchingR54.exists_original_odd_field_pair
#print Feit.HigherBPairedOddFieldMatchingR54.exists_original_odd_field_pair

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBPairedOriginalMatchingR54, `Feit.HigherBPairedOddFieldMatchingR54] do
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
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains placeholder: {declaration}"
