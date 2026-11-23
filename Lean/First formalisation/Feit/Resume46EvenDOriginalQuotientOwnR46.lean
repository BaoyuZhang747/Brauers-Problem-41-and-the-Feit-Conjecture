import Feit.AxiomGate
import Feit.EvenDOriginalLeviKernelIdentitiesR45
import Feit.EvenDOriginalLeviKernelFieldR45
import Feit.EvenDOriginalFieldQuotientR46
import Feit.EvenDOriginalQuotientMatchedR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Four new mathematical modules only (including two previously failed
R45 carryovers). Ten proposition controls plus one serialized quotient
identification; four module gates and inventories, three qualified type
reports. No previous successful audit is replayed. Direct-premise controls
are limited structural checks and printed deep terms may be elided.
Original source applicability remains a separate obligation. -/

run_cmd do
  for declaration in #[`Feit.EvenDOriginalLeviKernelIdentitiesR45.original_normal_covariance, `Feit.EvenDOriginalLeviKernelIdentitiesR45.original_intersection_inner, `Feit.EvenDOriginalLeviKernelIdentitiesR45.original_whole_centralizer_identity, `Feit.EvenDOriginalLeviKernelFieldR45.original_field_covariance, `Feit.EvenDOriginalLeviKernelFieldR45.original_scheme_power, `Feit.EvenDOriginalFieldQuotientR46.original_field_order, `Feit.EvenDOriginalFieldQuotientR46.original_field_generator, `Feit.EvenDOriginalQuotientMatchedR46.original_field_period, `Feit.EvenDOriginalQuotientMatchedR46.original_normal_field, `Feit.EvenDOriginalQuotientMatchedR46.original_toral_A1_matched, `Feit.EvenDOriginalFieldQuotientR46.quotientEquiv] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalLeviKernelIdentitiesR45
feit_assert_module_axioms Feit.EvenDOriginalLeviKernelFieldR45
feit_assert_module_axioms Feit.EvenDOriginalFieldQuotientR46
feit_assert_module_axioms Feit.EvenDOriginalQuotientMatchedR46

feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalLeviKernelIdentitiesR45.original_normal_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalLeviKernelIdentitiesR45.original_intersection_inner
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalLeviKernelIdentitiesR45.original_whole_centralizer_identity
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalLeviKernelFieldR45.original_field_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalLeviKernelFieldR45.original_scheme_power
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFieldQuotientR46.original_field_order
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFieldQuotientR46.original_field_generator
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalQuotientMatchedR46.original_field_period
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalQuotientMatchedR46.original_normal_field
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalQuotientMatchedR46.original_toral_A1_matched

-- quotientEquiv is data; the logical-premise heuristic is inapplicable.
feit_report_type Feit.EvenDOriginalLeviKernelIdentitiesR45.original_whole_centralizer_identity
feit_report_type Feit.EvenDOriginalFieldQuotientR46.original_field_generator
feit_report_type Feit.EvenDOriginalQuotientMatchedR46.original_toral_A1_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalLeviKernelIdentitiesR45, `Feit.EvenDOriginalLeviKernelFieldR45, `Feit.EvenDOriginalFieldQuotientR46, `Feit.EvenDOriginalQuotientMatchedR46] do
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
