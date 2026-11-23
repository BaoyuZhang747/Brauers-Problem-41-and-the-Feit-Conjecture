import Feit.AxiomGate
import Feit.E8CubicOriginalPureFourR51
import Feit.E8CubicOriginalRelativeUnitsR51
import Feit.E8CubicOriginalRelativeCRTR51

/-! First new-only audit of the exact pure finite action and literal
relative Galois/CRT coordinates. All three exact native parents must have
passed before installation. No prior cyclotomic or phase audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalPureFourR51.pureUnit,
    `Feit.E8CubicOriginalPureFourR51.pureUnit_left,
    `Feit.E8CubicOriginalPureFourR51.pureUnit_right,
    `Feit.E8CubicOriginalPureFourR51.lifted_root_action,
    `Feit.E8CubicOriginalPureFourR51.exists_original_pure_four_action,
    `Feit.E8CubicOriginalRelativeUnitsR51.original_relative_exponent_iff,
    `Feit.E8CubicOriginalRelativeUnitsR51.originalRelativeExponentEquiv,
    `Feit.E8CubicOriginalRelativeUnitsR51.originalRelativeExponentEquiv_apply,
    `Feit.E8CubicOriginalRelativeCRTR51.reduction_of_crt,
    `Feit.E8CubicOriginalRelativeCRTR51.originalKernelCRTEquiv,
    `Feit.E8CubicOriginalRelativeCRTR51.originalRelativeCRTEquiv,
    `Feit.E8CubicOriginalRelativeCRTR51.pureUnit_mod_three,
    `Feit.E8CubicOriginalRelativeCRTR51.originalPureFiniteAutomorphism,
    `Feit.E8CubicOriginalRelativeCRTR51.originalRelativeCRTEquiv_pure] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalPureFourR51
feit_assert_module_axioms Feit.E8CubicOriginalRelativeUnitsR51
feit_assert_module_axioms Feit.E8CubicOriginalRelativeCRTR51
feit_report_type Feit.E8CubicOriginalPureFourR51.pureUnit
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPureFourR51.pureUnit_left
feit_report_type Feit.E8CubicOriginalPureFourR51.pureUnit_left
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPureFourR51.pureUnit_right
feit_report_type Feit.E8CubicOriginalPureFourR51.pureUnit_right
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPureFourR51.lifted_root_action
feit_report_type Feit.E8CubicOriginalPureFourR51.lifted_root_action
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPureFourR51.exists_original_pure_four_action
feit_report_type Feit.E8CubicOriginalPureFourR51.exists_original_pure_four_action
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRelativeUnitsR51.original_relative_exponent_iff
feit_report_type Feit.E8CubicOriginalRelativeUnitsR51.original_relative_exponent_iff
feit_report_type Feit.E8CubicOriginalRelativeUnitsR51.originalRelativeExponentEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRelativeUnitsR51.originalRelativeExponentEquiv_apply
feit_report_type Feit.E8CubicOriginalRelativeUnitsR51.originalRelativeExponentEquiv_apply
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRelativeCRTR51.reduction_of_crt
feit_report_type Feit.E8CubicOriginalRelativeCRTR51.reduction_of_crt
feit_report_type Feit.E8CubicOriginalRelativeCRTR51.originalKernelCRTEquiv
feit_report_type Feit.E8CubicOriginalRelativeCRTR51.originalRelativeCRTEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRelativeCRTR51.pureUnit_mod_three
feit_report_type Feit.E8CubicOriginalRelativeCRTR51.pureUnit_mod_three
feit_report_type Feit.E8CubicOriginalRelativeCRTR51.originalPureFiniteAutomorphism
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRelativeCRTR51.originalRelativeCRTEquiv_pure
feit_report_type Feit.E8CubicOriginalRelativeCRTR51.originalRelativeCRTEquiv_pure

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E8CubicOriginalPureFourR51,
    `Feit.E8CubicOriginalRelativeUnitsR51,
    `Feit.E8CubicOriginalRelativeCRTR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
