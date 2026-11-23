import Feit.AxiomGate
import Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53

/-! First new-only stored-expression and focused semantic audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.Vec,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.Mat,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.parameter4,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.mu,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.beta,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.centralRoot,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.lattice4,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.w,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflectionMu,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.v0,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.v1,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.inverter,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflections_and_commutation,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflection_entries,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflection_mu_entries,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.actual_integral_roots,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_parameter_shifts,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_parameter_fixed,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.full_parameter_stabilizer,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.eight_distinct_components,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_mu_action,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.inverter_identities,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graphCycle2,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graphSwap2,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.cycleIndex,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.swapIndex,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_frame,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_relations_and_fixed_vectors,
      `Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_reflection_transport] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.Vec
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.Mat
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.parameter4
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.mu
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.beta
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.centralRoot
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.lattice4
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.w
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflectionMu
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.v0
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.v1
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.inverter
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflections_and_commutation
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflections_and_commutation
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflections_and_commutation
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflection_entries
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflection_entries
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflection_entries
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflection_mu_entries
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflection_mu_entries
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.reflection_mu_entries
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.actual_integral_roots
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.actual_integral_roots
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.actual_integral_roots
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_parameter_shifts
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_parameter_shifts
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_parameter_shifts
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_parameter_fixed
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_parameter_fixed
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_parameter_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.full_parameter_stabilizer
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.full_parameter_stabilizer
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.full_parameter_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.eight_distinct_components
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.eight_distinct_components
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.eight_distinct_components
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_mu_action
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_mu_action
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.component_mu_action
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.inverter_identities
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.inverter_identities
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.inverter_identities
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graphCycle2
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graphSwap2
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.cycleIndex
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.swapIndex
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_frame
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_frame
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_frame
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_relations_and_fixed_vectors
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_relations_and_fixed_vectors
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_relations_and_fixed_vectors
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_reflection_transport
feit_report_type Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_reflection_transport
#print Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53.graph_reflection_transport

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddD4QuasiIsolatedOrderFourCoordinatesR53] do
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
