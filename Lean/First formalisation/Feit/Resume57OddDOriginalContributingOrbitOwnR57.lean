import Feit.AxiomGate
import Feit.OddDOriginalContributingOrbitR57

/-! First new-only audit of the original same-projector occurrence and unique contributing base orbit.
Exact passed mathematical parent is mandatory before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalContributingOrbitR57.nonzero_projector_index,
      `Feit.OddDOriginalContributingOrbitR57.incidence_projector_nonzero,
      `Feit.OddDOriginalContributingOrbitR57.original_contributing_orbit] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalContributingOrbitR57
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalContributingOrbitR57.nonzero_projector_index
feit_report_type Feit.OddDOriginalContributingOrbitR57.nonzero_projector_index
#print Feit.OddDOriginalContributingOrbitR57.nonzero_projector_index
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalContributingOrbitR57.incidence_projector_nonzero
feit_report_type Feit.OddDOriginalContributingOrbitR57.incidence_projector_nonzero
#print Feit.OddDOriginalContributingOrbitR57.incidence_projector_nonzero
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalContributingOrbitR57.original_contributing_orbit
feit_report_type Feit.OddDOriginalContributingOrbitR57.original_contributing_orbit
#print Feit.OddDOriginalContributingOrbitR57.original_contributing_orbit

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalContributingOrbitR57] do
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
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

