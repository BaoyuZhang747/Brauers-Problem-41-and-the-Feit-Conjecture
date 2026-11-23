import Feit.AxiomGate
import Feit.E7MixedOriginalLowerConstructionR49
import Feit.E7MixedOriginalCentralSeparationR49
import Feit.E7MixedOriginalNormalFieldR49
import Feit.E7MixedOriginalRootPeriodsR49
import Feit.E7MixedOriginalNormalRestrictionR49

/-! New-only audit of the original lower construction, central separation,
exact field and actual cyclotomic root deductions. Five new modules only;
no replay of the previous seven-module audit and no whole E7 claim. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalLowerConstructionR49.exists_original_lower_construction,
      `Feit.E7MixedOriginalCentralSeparationR49.original_center_disjoint,
      `Feit.E7MixedOriginalCentralSeparationR49.original_torus_disjoint,
      `Feit.E7MixedOriginalNormalFieldR49.original_normal_field,
      `Feit.E7MixedOriginalRootPeriodsR49.even_field_period,
      `Feit.E7MixedOriginalRootPeriodsR49.eta_negative,
      `Feit.E7MixedOriginalRootPeriodsR49.eta_period,
      `Feit.E7MixedOriginalRootPeriodsR49.phase_power,
      `Feit.E7MixedOriginalNormalRestrictionR49.original_normal_restriction] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalLowerConstructionR49
feit_assert_module_axioms Feit.E7MixedOriginalCentralSeparationR49
feit_assert_module_axioms Feit.E7MixedOriginalNormalFieldR49
feit_assert_module_axioms Feit.E7MixedOriginalRootPeriodsR49
feit_assert_module_axioms Feit.E7MixedOriginalNormalRestrictionR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLowerConstructionR49.exists_original_lower_construction
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCentralSeparationR49.original_center_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCentralSeparationR49.original_torus_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalFieldR49.original_normal_field
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalRootPeriodsR49.even_field_period
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalRootPeriodsR49.eta_negative
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalRootPeriodsR49.eta_period
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalRootPeriodsR49.phase_power
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalNormalRestrictionR49.original_normal_restriction
feit_report_type Feit.E7MixedOriginalLowerConstructionR49.exists_original_lower_construction
feit_report_type Feit.E7MixedOriginalCentralSeparationR49.original_torus_disjoint
feit_report_type Feit.E7MixedOriginalNormalRestrictionR49.original_normal_restriction

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalLowerConstructionR49, `Feit.E7MixedOriginalCentralSeparationR49, `Feit.E7MixedOriginalNormalFieldR49, `Feit.E7MixedOriginalRootPeriodsR49, `Feit.E7MixedOriginalNormalRestrictionR49] do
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
