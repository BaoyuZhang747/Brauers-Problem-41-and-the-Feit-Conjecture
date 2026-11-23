import Feit.AxiomGate
import Feit.E8CubicOriginalRegularRootSpanR51

/-! First new-only audit of the original order-thirty invariant root span and same centralizer deductions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E8CubicOriginalRegularRootSpanR51.original_root_span_dichotomy,
      `Feit.E8CubicOriginalRegularRootSpanR51.original_order_dvd_centralizer_center,
      `Feit.E8CubicOriginalRegularRootSpanR51.original_rank_eight_center_prime_bound,
      `Feit.E8CubicOriginalRegularRootSpanR51.original_regular_centralizer,
      `Feit.E8CubicOriginalRegularRootSpanR51.original_commuting_and_power_in_torus] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalRegularRootSpanR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRegularRootSpanR51.original_root_span_dichotomy
feit_report_type Feit.E8CubicOriginalRegularRootSpanR51.original_root_span_dichotomy
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRegularRootSpanR51.original_order_dvd_centralizer_center
feit_report_type Feit.E8CubicOriginalRegularRootSpanR51.original_order_dvd_centralizer_center
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRegularRootSpanR51.original_rank_eight_center_prime_bound
feit_report_type Feit.E8CubicOriginalRegularRootSpanR51.original_rank_eight_center_prime_bound
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRegularRootSpanR51.original_regular_centralizer
feit_report_type Feit.E8CubicOriginalRegularRootSpanR51.original_regular_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRegularRootSpanR51.original_commuting_and_power_in_torus
feit_report_type Feit.E8CubicOriginalRegularRootSpanR51.original_commuting_and_power_in_torus
#print Feit.E8CubicOriginalRegularRootSpanR51.original_regular_centralizer

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalRegularRootSpanR51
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
