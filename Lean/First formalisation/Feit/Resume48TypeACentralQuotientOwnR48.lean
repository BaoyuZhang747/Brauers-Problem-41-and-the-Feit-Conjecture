import Feit.AxiomGate
import Feit.TypeAOriginalCentralQuotientR48
import Feit.TypeAOriginalQuotientRealizationR48

/-! New central-quotient application only. Thirteen selected serialized checks,
two module axiom gates and inventories, five limited direct-premise controls,
and three type reports, which may elide deep terms. These checks do not inhabit the original standard
source inputs or upgrade the induced actor to all quotient automorphisms. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TypeAOriginalCentralQuotientR48.sourceKernelCharacteristic, `Feit.TypeAOriginalCentralQuotientR48.normalKernelCharacteristic, `Feit.TypeAOriginalCentralQuotientR48.ambientKernel_le_centralKernel, `Feit.TypeAOriginalCentralQuotientR48.quotientPair, `Feit.TypeAOriginalCentralQuotientR48.originalProjection_kernel, `Feit.TypeAOriginalCentralQuotientR48.quotientEquiv, `Feit.TypeAOriginalCentralQuotientR48.original_character, `Feit.TypeAOriginalCentralQuotientR48.quotient_action_projection, `Feit.TypeAOriginalQuotientRealizationR48.quotientEquiv_projection, `Feit.TypeAOriginalQuotientRealizationR48.quotientCharacter_inflates, `Feit.TypeAOriginalQuotientRealizationR48.quotientActor, `Feit.TypeAOriginalQuotientRealizationR48.realization, `Feit.TypeAOriginalQuotientRealizationR48.realization_action_projection] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TypeAOriginalCentralQuotientR48
feit_assert_module_axioms Feit.TypeAOriginalQuotientRealizationR48
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOriginalCentralQuotientR48.quotientPair
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOriginalCentralQuotientR48.original_character
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOriginalCentralQuotientR48.quotient_action_projection
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOriginalQuotientRealizationR48.realization
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAOriginalQuotientRealizationR48.realization_action_projection
feit_report_type Feit.TypeAOriginalQuotientRealizationR48.realization
feit_report_type Feit.TypeAOriginalCentralQuotientR48.quotientPair
feit_report_type Feit.TypeAOriginalCentralQuotientR48.quotient_action_projection

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TypeAOriginalCentralQuotientR48, `Feit.TypeAOriginalQuotientRealizationR48] do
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
