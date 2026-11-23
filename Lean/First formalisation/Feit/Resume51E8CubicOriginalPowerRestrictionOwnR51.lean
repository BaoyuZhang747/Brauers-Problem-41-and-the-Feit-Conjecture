import Feit.AxiomGate
import Feit.E8CubicOriginalRestrictionPhaseR51
import Feit.E8CubicOriginalPowerRestrictionBrauerR51

/-! First new-only audit of literal power restriction and the same residual
Brauer caller. Earlier global inertia, Brauer and codegree audits are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E8CubicOriginalRestrictionPhaseR51.powerCarrier,
      `Feit.E8CubicOriginalRestrictionPhaseR51.powerGenerator,
      `Feit.E8CubicOriginalRestrictionPhaseR51.original_power_quotient_generator,
      `Feit.E8CubicOriginalRestrictionPhaseR51.original_restriction_returnLine,
      `Feit.E8CubicOriginalRestrictionPhaseR51.original_restriction_scalar_power,
      `Feit.E8CubicOriginalRestrictionPhaseR51.original_restriction_phase_power,
      `Feit.E8CubicOriginalPowerRestrictionBrauerR51.original_residual_trivial_via_power_restriction] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalRestrictionPhaseR51
feit_assert_module_axioms Feit.E8CubicOriginalPowerRestrictionBrauerR51
feit_report_type Feit.E8CubicOriginalRestrictionPhaseR51.powerCarrier
feit_report_type Feit.E8CubicOriginalRestrictionPhaseR51.powerGenerator
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRestrictionPhaseR51.original_power_quotient_generator
feit_report_type Feit.E8CubicOriginalRestrictionPhaseR51.original_power_quotient_generator
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRestrictionPhaseR51.original_restriction_returnLine
feit_report_type Feit.E8CubicOriginalRestrictionPhaseR51.original_restriction_returnLine
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRestrictionPhaseR51.original_restriction_scalar_power
feit_report_type Feit.E8CubicOriginalRestrictionPhaseR51.original_restriction_scalar_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalRestrictionPhaseR51.original_restriction_phase_power
feit_report_type Feit.E8CubicOriginalRestrictionPhaseR51.original_restriction_phase_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalPowerRestrictionBrauerR51.original_residual_trivial_via_power_restriction
feit_report_type Feit.E8CubicOriginalPowerRestrictionBrauerR51.original_residual_trivial_via_power_restriction

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8CubicOriginalRestrictionPhaseR51,
      `Feit.E8CubicOriginalPowerRestrictionBrauerR51] do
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
