import Feit.AxiomGate
import Feit.E8A4OriginalNormalizerActionR50

/-! New-only original root-action/normalizer kernel audit.
Original algebraic X,T,psi source attachment remains separate.
The canonical and negative-glue audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E8A4OriginalNormalizerActionR50.Source,
      `Feit.E8A4OriginalNormalizerActionR50.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_STRUCTURAL_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Selected source/constructor type contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[
      `Feit.E8A4OriginalNormalizerActionR50.Source.original_weyl_trivial,
      `Feit.E8A4OriginalNormalizerActionR50.Source.original_reduction,
      `Feit.E8A4OriginalNormalizerActionR50.Source.original_kernel,
      `Feit.E8A4OriginalNormalizerActionR50.Source.original_turn_value,
      `Feit.E8A4OriginalNormalizerActionR50.Source.original_range,
      `Feit.E8A4OriginalNormalizerActionR50.Source.originalQuotientEquiv,
      `Feit.E8A4OriginalNormalizerActionR50.Source.original_quotient_action,
      `Feit.E8A4OriginalNormalizerActionR50.Source.original_quotient_card,
      `Feit.E8A4OriginalNormalizerActionR50.Source.original_quotient_cyclic,
      `Feit.E8A4OriginalNormalizerActionR50.Source.original_every_lift_order,
      `Feit.E8A4OriginalNormalizerActionR50.Source.original_every_lift_generates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8A4OriginalNormalizerActionR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerActionR50.Source.original_weyl_trivial
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerActionR50.Source.original_reduction
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerActionR50.Source.original_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerActionR50.Source.original_turn_value
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerActionR50.Source.original_range
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerActionR50.Source.original_quotient_action
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerActionR50.Source.original_quotient_card
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerActionR50.Source.original_quotient_cyclic
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerActionR50.Source.original_every_lift_order
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNormalizerActionR50.Source.original_every_lift_generates
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.mk
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.original_weyl_trivial
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.original_reduction
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.original_kernel
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.original_turn_value
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.original_range
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.originalQuotientEquiv
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.original_quotient_action
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.original_quotient_card
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.original_quotient_cyclic
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.original_every_lift_order
feit_report_type Feit.E8A4OriginalNormalizerActionR50.Source.original_every_lift_generates
#print Feit.E8A4OriginalNormalizerActionR50.Source.original_kernel
#print Feit.E8A4OriginalNormalizerActionR50.Source.original_every_lift_generates

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4OriginalNormalizerActionR50] do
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
