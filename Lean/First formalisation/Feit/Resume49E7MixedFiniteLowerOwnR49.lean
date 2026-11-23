import Feit.AxiomGate
import Feit.E7MixedOriginalFiniteLangR49
import Feit.E7MixedOriginalCarrierLowerR49
import Feit.E7MixedOriginalFiniteLowerR49

/-! New-only finite original Lang/lower audit: 42 serialized values, 12 structural
definitions, 30 limited direct controls, three module gates/inventories and
eight bounded type reports. All three exact native parents must pass first.
The original Lang/Levi/torus and published field inputs remain explicit; no
prior audit replay or whole mixed-factor claim. Printed elisions remain qualified. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7MixedOriginalFiniteLangR49.derived_stable,
    `Feit.E7MixedOriginalFiniteLangR49.baseFinite,
    `Feit.E7MixedOriginalFiniteLangR49.lowerFinite,
    `Feit.E7MixedOriginalFiniteLangR49.correctedFinite,
    `Feit.E7MixedOriginalFiniteLangR49.carrierFinite,
    `Feit.E7MixedOriginalFiniteLangR49.baseEquiv,
    `Feit.E7MixedOriginalFiniteLangR49.coordinatesFinite,
    `Feit.E7MixedOriginalFiniteLangR49.cFinite,
    `Feit.E7MixedOriginalFiniteLangR49.uFinite,
    `Feit.E7MixedOriginalFiniteLangR49.deltaFinite,
    `Feit.E7MixedOriginalFiniteLangR49.coordinates_c,
    `Feit.E7MixedOriginalFiniteLangR49.coordinates_u,
    `Feit.E7MixedOriginalFiniteLangR49.coordinates_delta,
    `Feit.E7MixedOriginalFiniteLangR49.cFinite_value,
    `Feit.E7MixedOriginalFiniteLangR49.uFinite_value,
    `Feit.E7MixedOriginalFiniteLangR49.deltaFinite_value,
    `Feit.E7MixedOriginalFiniteLangR49.original_normalizer,
    `Feit.E7MixedOriginalFiniteLangR49.original_power,
    `Feit.E7MixedOriginalFiniteLangR49.cFinite_mem_lower,
    `Feit.E7MixedOriginalFiniteLangR49.uFinite_mem_lower,
    `Feit.E7MixedOriginalFiniteLangR49.original_lower_fixed,
    `Feit.E7MixedOriginalFiniteLangR49.original_diagonal_action,
    `Feit.E7MixedOriginalFiniteLangR49.carrierFinite_transport,
    `Feit.E7MixedOriginalFiniteLangR49.normalFinite,
    `Feit.E7MixedOriginalFiniteLangR49.modelFinite,
    `Feit.E7MixedOriginalFiniteLangR49.normalFinite_transport,
    `Feit.E7MixedOriginalFiniteLangR49.modelFinite_mk,
    `Feit.E7MixedOriginalFiniteLangR49.original_corrected_coordinates,
    `Feit.E7MixedOriginalFiniteLangR49.original_base_field,
    `Feit.E7MixedOriginalFiniteLangR49.original_lower_normal,
    `Feit.E7MixedOriginalFiniteLangR49.original_lower_coordinates,
    `Feit.E7MixedOriginalFiniteLangR49.original_diagonal_outside,
    `Feit.E7MixedOriginalFiniteLangR49.original_diagonal_coordinates,
    `Feit.E7MixedOriginalFiniteLangR49.original_diagonal_coordinates_of_gate,
    `Feit.E7MixedOriginalFiniteLangR49.adjointFinite,
    `Feit.E7MixedOriginalFiniteLangR49.baseFinite_le_adjoint,
    `Feit.E7MixedOriginalFiniteLangR49.normalFinite_le_adjoint,
    `Feit.E7MixedOriginalFiniteLangR49.original_period,
    `Feit.E7MixedOriginalFiniteLangR49.original_base_words,
    `Feit.E7MixedOriginalFiniteLangR49.original_cover_and_proper,
    `Feit.E7MixedOriginalCarrierLowerR49.exists_original_carrier_lower,
    `Feit.E7MixedOriginalFiniteLowerR49.exists_original_finite_lower] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
feit_assert_module_axioms Feit.E7MixedOriginalFiniteLangR49
feit_assert_module_axioms Feit.E7MixedOriginalCarrierLowerR49
feit_assert_module_axioms Feit.E7MixedOriginalFiniteLowerR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.derived_stable
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.coordinates_c
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.coordinates_u
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.coordinates_delta
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.cFinite_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.uFinite_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.deltaFinite_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_normalizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_power
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.cFinite_mem_lower
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.uFinite_mem_lower
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_lower_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_diagonal_action
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.carrierFinite_transport
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.normalFinite_transport
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.modelFinite_mk
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_corrected_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_base_field
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_lower_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_lower_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_diagonal_outside
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_diagonal_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_diagonal_coordinates_of_gate
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.baseFinite_le_adjoint
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.normalFinite_le_adjoint
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_period
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_base_words
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLangR49.original_cover_and_proper
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCarrierLowerR49.exists_original_carrier_lower
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalFiniteLowerR49.exists_original_finite_lower
feit_report_type Feit.E7MixedOriginalFiniteLangR49.coordinatesFinite
feit_report_type Feit.E7MixedOriginalFiniteLangR49.original_corrected_coordinates
feit_report_type Feit.E7MixedOriginalFiniteLangR49.original_diagonal_coordinates_of_gate
feit_report_type Feit.E7MixedOriginalFiniteLangR49.original_cover_and_proper
feit_report_type Feit.E7MixedOriginalFiniteLangR49.original_period
feit_report_type Feit.E7MixedOriginalFiniteLangR49.original_base_words
feit_report_type Feit.E7MixedOriginalCarrierLowerR49.exists_original_carrier_lower
feit_report_type Feit.E7MixedOriginalFiniteLowerR49.exists_original_finite_lower

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalFiniteLangR49, `Feit.E7MixedOriginalCarrierLowerR49, `Feit.E7MixedOriginalFiniteLowerR49] do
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
