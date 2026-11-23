import Feit.AxiomGate
import Feit.E7MixedOriginalLangGeometryR49
import Feit.E7MixedOriginalLangCarrierR49
import Feit.E7MixedOriginalDerivedCosetR49

/-! New-only same-Lang geometry audit: three modules, twenty serialized
values and limited direct controls, three module gates/inventories and five
qualified bounded type reports. Original prime/torus/Lang/perfectness/gate
source applicability remains explicit. Auxiliary trivial-line normalizer
reuse is group-only. No earlier prime-Levi or carrier audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7MixedOriginalLangGeometryR49.original_lower_normal,
    `Feit.E7MixedOriginalLangGeometryR49.original_lower_fixed,
    `Feit.E7MixedOriginalLangGeometryR49.original_power,
    `Feit.E7MixedOriginalLangGeometryR49.original_field_coset,
    `Feit.E7MixedOriginalLangGeometryR49.original_period,
    `Feit.E7MixedOriginalLangGeometryR49.original_lower_torus_commute,
    `Feit.E7MixedOriginalLangGeometryR49.original_lower_torus_disjoint,
    `Feit.E7MixedOriginalLangGeometryR49.original_diagonal_action,
    `Feit.E7MixedOriginalLangCarrierR49.original_normalizer,
    `Feit.E7MixedOriginalLangCarrierR49.original_base_le_normal,
    `Feit.E7MixedOriginalLangCarrierR49.original_generator_spans,
    `Feit.E7MixedOriginalLangCarrierR49.original_base_commutative,
    `Feit.E7MixedOriginalLangCarrierR49.original_power_mem,
    `Feit.E7MixedOriginalLangCarrierR49.original_intersection,
    `Feit.E7MixedOriginalLangCarrierR49.original_lower_derived,
    `Feit.E7MixedOriginalLangCarrierR49.original_cover_and_proper,
    `Feit.E7MixedOriginalDerivedCosetR49.original_left_mem_derived,
    `Feit.E7MixedOriginalDerivedCosetR49.original_correction_mem_derived,
    `Feit.E7MixedOriginalDerivedCosetR49.original_derived_coset,
    `Feit.E7MixedOriginalDerivedCosetR49.original_power_derived_coset] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
feit_assert_module_axioms Feit.E7MixedOriginalLangGeometryR49
feit_assert_module_axioms Feit.E7MixedOriginalLangCarrierR49
feit_assert_module_axioms Feit.E7MixedOriginalDerivedCosetR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangGeometryR49.original_lower_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangGeometryR49.original_lower_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangGeometryR49.original_power
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangGeometryR49.original_field_coset
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangGeometryR49.original_period
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangGeometryR49.original_lower_torus_commute
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangGeometryR49.original_lower_torus_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangGeometryR49.original_diagonal_action
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangCarrierR49.original_normalizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangCarrierR49.original_base_le_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangCarrierR49.original_generator_spans
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangCarrierR49.original_base_commutative
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangCarrierR49.original_power_mem
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangCarrierR49.original_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangCarrierR49.original_lower_derived
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLangCarrierR49.original_cover_and_proper
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalDerivedCosetR49.original_left_mem_derived
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalDerivedCosetR49.original_correction_mem_derived
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalDerivedCosetR49.original_derived_coset
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalDerivedCosetR49.original_power_derived_coset
feit_report_type Feit.E7MixedOriginalLangGeometryR49.original_power
feit_report_type Feit.E7MixedOriginalLangGeometryR49.original_diagonal_action
feit_report_type Feit.E7MixedOriginalLangCarrierR49.original_intersection
feit_report_type Feit.E7MixedOriginalLangCarrierR49.original_cover_and_proper

feit_report_type Feit.E7MixedOriginalDerivedCosetR49.original_derived_coset

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalLangGeometryR49, `Feit.E7MixedOriginalLangCarrierR49, `Feit.E7MixedOriginalDerivedCosetR49] do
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
