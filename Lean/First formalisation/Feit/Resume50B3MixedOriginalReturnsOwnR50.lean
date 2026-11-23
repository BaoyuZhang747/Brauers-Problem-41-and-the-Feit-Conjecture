import Feit.AxiomGate
import Feit.B3MixedOriginalVirtualReturnR50
import Feit.B3MixedOriginalCarrierReturnR50
import Feit.B3MixedOriginalInducedReturnR50
import Feit.B3MixedOriginalSignedRestrictionR50

/-! First new-only mixed return cohort: 14 exact selected values, 12 limited direct controls, four module gates/inventories and bounded final type reports. All four exact parents must actually pass before first admission. Original mixed geometry, series, signed pairing and common-phase application remain separate; these are reusable connections, not a whole proposition. No prior audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3MixedOriginalVirtualReturnR50.original_virtual_return, `Feit.B3MixedOriginalCarrierReturnR50.normalizing_line_ext, `Feit.B3MixedOriginalCarrierReturnR50.original_carrier_return, `Feit.B3MixedOriginalCarrierReturnR50.exists_original_carrier_returns, `Feit.B3MixedOriginalInducedReturnR50.inducedLine, `Feit.B3MixedOriginalInducedReturnR50.inducedLine_character, `Feit.B3MixedOriginalInducedReturnR50.inducedLine_closure, `Feit.B3MixedOriginalInducedReturnR50.inducedLine_closure_return, `Feit.B3MixedOriginalInducedReturnR50.signed_induction_return, `Feit.B3MixedOriginalInducedReturnR50.original_signed_upper, `Feit.B3MixedOriginalSignedRestrictionR50.normalInduced, `Feit.B3MixedOriginalSignedRestrictionR50.inducedLine_restriction, `Feit.B3MixedOriginalSignedRestrictionR50.signed_normal_restriction, `Feit.B3MixedOriginalSignedRestrictionR50.original_upper_from_normal_pairing] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3MixedOriginalVirtualReturnR50
feit_assert_module_axioms Feit.B3MixedOriginalCarrierReturnR50
feit_assert_module_axioms Feit.B3MixedOriginalInducedReturnR50
feit_assert_module_axioms Feit.B3MixedOriginalSignedRestrictionR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalVirtualReturnR50.original_virtual_return
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCarrierReturnR50.normalizing_line_ext
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCarrierReturnR50.original_carrier_return
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalCarrierReturnR50.exists_original_carrier_returns
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalInducedReturnR50.inducedLine_character
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalInducedReturnR50.inducedLine_closure
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalInducedReturnR50.inducedLine_closure_return
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalInducedReturnR50.signed_induction_return
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalInducedReturnR50.original_signed_upper
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalSignedRestrictionR50.inducedLine_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalSignedRestrictionR50.signed_normal_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalSignedRestrictionR50.original_upper_from_normal_pairing
feit_report_type Feit.B3MixedOriginalVirtualReturnR50.original_virtual_return
feit_report_type Feit.B3MixedOriginalCarrierReturnR50.exists_original_carrier_returns
feit_report_type Feit.B3MixedOriginalInducedReturnR50.original_signed_upper
feit_report_type Feit.B3MixedOriginalSignedRestrictionR50.original_upper_from_normal_pairing
run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3MixedOriginalVirtualReturnR50, `Feit.B3MixedOriginalCarrierReturnR50, `Feit.B3MixedOriginalInducedReturnR50, `Feit.B3MixedOriginalSignedRestrictionR50] do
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
