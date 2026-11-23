import Feit.AxiomGate
import Feit.B3MixedOriginalCarrierMatchedR51
import Feit.B3MixedOriginalEightBranchR51
import Feit.B3MixedOriginalLowerDataR51

/-! First new-only original carrier/eight-branch/root-data audit. Four values/types, four limited direct controls and three complete inventories/axiom gates. Older geometry/matched audits are not replayed. Actual eight-label/fullactor and ninth application remain separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.B3MixedOriginalCarrierMatchedR51.original_carrier_matched,
    `Feit.B3MixedOriginalEightBranchR51.original_eight_branch,
    `Feit.B3MixedOriginalLowerDataR51.inside_proper,
    `Feit.B3MixedOriginalLowerDataR51.original_faithful_data] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3MixedOriginalCarrierMatchedR51
feit_assert_module_axioms Feit.B3MixedOriginalEightBranchR51
feit_assert_module_axioms Feit.B3MixedOriginalLowerDataR51
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCarrierMatchedR51.original_carrier_matched
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalEightBranchR51.original_eight_branch
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerDataR51.inside_proper
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLowerDataR51.original_faithful_data
feit_report_type Feit.B3MixedOriginalCarrierMatchedR51.original_carrier_matched
feit_report_type Feit.B3MixedOriginalEightBranchR51.original_eight_branch
feit_report_type Feit.B3MixedOriginalLowerDataR51.inside_proper
feit_report_type Feit.B3MixedOriginalLowerDataR51.original_faithful_data

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.B3MixedOriginalCarrierMatchedR51,
    `Feit.B3MixedOriginalEightBranchR51,
    `Feit.B3MixedOriginalLowerDataR51] do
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
