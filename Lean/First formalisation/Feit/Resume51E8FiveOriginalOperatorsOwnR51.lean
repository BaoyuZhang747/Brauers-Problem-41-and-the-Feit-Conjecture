import Feit.AxiomGate
import Feit.E8FiveOriginalSquareExtensionsR51
import Feit.E8FiveOriginalPositiveInvolutionR51

/-! First audit of the two new original order-five operator deductions.
Only these five exports and their two complete module inventories are new.
The retained all-constituents, tensor-correction and label audits are reused.
Actual successful exact mathematical parents are required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 5000

run_cmd do
  for declaration in #[
    `Feit.E8FiveOriginalSquareExtensionsR51.square_generator_unit,
    `Feit.E8FiveOriginalSquareExtensionsR51.original_square_extensions,
    `Feit.E8FiveOriginalPositiveInvolutionR51.original_weyl_square_fixes,
    `Feit.E8FiveOriginalPositiveInvolutionR51.original_positive_involution,
    `Feit.E8FiveOriginalPositiveInvolutionR51.original_positive_even_period] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8FiveOriginalSquareExtensionsR51
feit_assert_module_axioms Feit.E8FiveOriginalPositiveInvolutionR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalSquareExtensionsR51.square_generator_unit
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalSquareExtensionsR51.original_square_extensions
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalPositiveInvolutionR51.original_weyl_square_fixes
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalPositiveInvolutionR51.original_positive_involution
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalPositiveInvolutionR51.original_positive_even_period
feit_report_type Feit.E8FiveOriginalSquareExtensionsR51.square_generator_unit
feit_report_type Feit.E8FiveOriginalSquareExtensionsR51.original_square_extensions
feit_report_type Feit.E8FiveOriginalPositiveInvolutionR51.original_weyl_square_fixes
feit_report_type Feit.E8FiveOriginalPositiveInvolutionR51.original_positive_involution
feit_report_type Feit.E8FiveOriginalPositiveInvolutionR51.original_positive_even_period

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8FiveOriginalSquareExtensionsR51,
      `Feit.E8FiveOriginalPositiveInvolutionR51] do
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
