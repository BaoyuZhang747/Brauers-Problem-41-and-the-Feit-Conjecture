import Feit.AxiomGate
import Feit.E6TwistedPrincipalLabelsR46
import Feit.E6TwistedOriginalSeriesCensusR46
import Feit.E6TwistedCuspidalLowerRestrictionR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Three newly compiled applications only: original twenty-plus-two trace
census and actual cuspidal lower restriction. The labels live in their own
module despite retaining the census namespace. Source applicability and
original family assembly remain separate from these limited controls. -/

run_cmd do
  for declaration in #[`Feit.E6TwistedOriginalSeriesCensusR46.PrincipalLabel, `Feit.E6TwistedOriginalSeriesCensusR46.principalLabelFintype, `Feit.E6TwistedOriginalSeriesCensusR46.even_iff_nonstaircase, `Feit.E6TwistedOriginalSeriesCensusR46.principal_label_card, `Feit.E6TwistedOriginalSeriesCensusR46.actualMap, `Feit.E6TwistedOriginalSeriesCensusR46.actualMap_injective, `Feit.E6TwistedOriginalSeriesCensusR46.original_twenty_two_bijective, `Feit.E6TwistedOriginalSeriesCensusR46.original_twenty_two_exhaustion, `Feit.E6TwistedCuspidalLowerRestrictionR46.original_lambda_restriction, `Feit.E6TwistedCuspidalLowerRestrictionR46.original_lower_map_restriction] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedPrincipalLabelsR46
feit_assert_module_axioms Feit.E6TwistedOriginalSeriesCensusR46
feit_assert_module_axioms Feit.E6TwistedCuspidalLowerRestrictionR46

feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalSeriesCensusR46.even_iff_nonstaircase
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalSeriesCensusR46.principal_label_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalSeriesCensusR46.actualMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalSeriesCensusR46.original_twenty_two_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalSeriesCensusR46.original_twenty_two_exhaustion
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedCuspidalLowerRestrictionR46.original_lambda_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedCuspidalLowerRestrictionR46.original_lower_map_restriction

feit_report_type Feit.E6TwistedOriginalSeriesCensusR46.original_twenty_two_bijective
feit_report_type Feit.E6TwistedCuspidalLowerRestrictionR46.original_lower_map_restriction

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedPrincipalLabelsR46, `Feit.E6TwistedOriginalSeriesCensusR46, `Feit.E6TwistedCuspidalLowerRestrictionR46] do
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
