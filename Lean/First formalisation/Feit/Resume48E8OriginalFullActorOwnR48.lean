import Feit.AxiomGate
import Feit.E8RankOneOriginalFullActorR48

/-! New original E8 full-actor adapter only: seven selected serialized
values, one module gate and inventory, two limited direct-premise controls,
and two bounded type reports. OriginalRealization is explicitly an internal
adapter from an already constructed pair; the public series theorem constructs
that pair from the original cited series inputs. These checks do not inhabit
those source inputs or assert universal equivalence to another relation model.
Printed types may elide deep terms; serialized placeholder checks are exact. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E8RankOneOriginalFullActorR48.original_intersection,
      `Feit.E8RankOneOriginalFullActorR48.original_intersection_proper,
      `Feit.E8RankOneOriginalFullActorR48.original_parabolic_image,
      `Feit.E8RankOneOriginalFullActorR48.original_centralizer,
      `Feit.E8RankOneOriginalFullActorR48.original_conjugation_surjective,
      `Feit.E8RankOneOriginalFullActorR48.originalRealization,
      `Feit.E8RankOneOriginalFullActorR48.original_series_full_actor] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RankOneOriginalFullActorR48
feit_assert_no_direct_conclusion_hypothesis Feit.E8RankOneOriginalFullActorR48.original_parabolic_image
feit_assert_no_direct_conclusion_hypothesis Feit.E8RankOneOriginalFullActorR48.original_series_full_actor
feit_report_type Feit.E8RankOneOriginalFullActorR48.originalRealization
feit_report_type Feit.E8RankOneOriginalFullActorR48.original_series_full_actor

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8RankOneOriginalFullActorR48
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
