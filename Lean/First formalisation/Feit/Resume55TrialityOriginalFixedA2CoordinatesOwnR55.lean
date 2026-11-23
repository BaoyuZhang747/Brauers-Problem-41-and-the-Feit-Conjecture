import Feit.AxiomGate
import Feit.TrialityOriginalFixedA2CoordinatesR55

/-! First new-only audit of the literal triality-fixed closed A2 and simply connected/adjoint saturation.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityOriginalFixedA2CoordinatesR55.original_cartan,
      `Feit.TrialityOriginalFixedA2CoordinatesR55.original_fixed,
      `Feit.TrialityOriginalFixedA2CoordinatesR55.original_plane,
      `Feit.TrialityOriginalFixedA2CoordinatesR55.original_root_intersection,
      `Feit.TrialityOriginalFixedA2CoordinatesR55.original_closed,
      `Feit.TrialityOriginalFixedA2CoordinatesR55.original_coroot_span,
      `Feit.TrialityOriginalFixedA2CoordinatesR55.original_saturated,
      `Feit.TrialityOriginalFixedA2CoordinatesR55.original_adjoint_saturated] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalFixedA2CoordinatesR55
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFixedA2CoordinatesR55.original_cartan
feit_report_type Feit.TrialityOriginalFixedA2CoordinatesR55.original_cartan
#print Feit.TrialityOriginalFixedA2CoordinatesR55.original_cartan
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFixedA2CoordinatesR55.original_fixed
feit_report_type Feit.TrialityOriginalFixedA2CoordinatesR55.original_fixed
#print Feit.TrialityOriginalFixedA2CoordinatesR55.original_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFixedA2CoordinatesR55.original_plane
feit_report_type Feit.TrialityOriginalFixedA2CoordinatesR55.original_plane
#print Feit.TrialityOriginalFixedA2CoordinatesR55.original_plane
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFixedA2CoordinatesR55.original_root_intersection
feit_report_type Feit.TrialityOriginalFixedA2CoordinatesR55.original_root_intersection
#print Feit.TrialityOriginalFixedA2CoordinatesR55.original_root_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFixedA2CoordinatesR55.original_closed
feit_report_type Feit.TrialityOriginalFixedA2CoordinatesR55.original_closed
#print Feit.TrialityOriginalFixedA2CoordinatesR55.original_closed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFixedA2CoordinatesR55.original_coroot_span
feit_report_type Feit.TrialityOriginalFixedA2CoordinatesR55.original_coroot_span
#print Feit.TrialityOriginalFixedA2CoordinatesR55.original_coroot_span
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFixedA2CoordinatesR55.original_saturated
feit_report_type Feit.TrialityOriginalFixedA2CoordinatesR55.original_saturated
#print Feit.TrialityOriginalFixedA2CoordinatesR55.original_saturated
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFixedA2CoordinatesR55.original_adjoint_saturated
feit_report_type Feit.TrialityOriginalFixedA2CoordinatesR55.original_adjoint_saturated
#print Feit.TrialityOriginalFixedA2CoordinatesR55.original_adjoint_saturated

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalFixedA2CoordinatesR55] do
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
        throwError "Complete-inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Complete-inventory value contains a placeholder: {declaration}"

