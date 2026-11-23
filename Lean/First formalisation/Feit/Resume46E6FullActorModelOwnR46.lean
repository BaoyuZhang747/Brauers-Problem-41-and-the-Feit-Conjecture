import Feit.AxiomGate
import Feit.E6OriginalFullActorModelR46
import Feit.E6AllCoversAffordedModelR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Two NEW original K-model modules only: three serialized type/value
checks, two limited direct-conclusion checks, two qualified reports and
module inventories. fullActorModel is data, not a theorem with a logical
conclusion. Printed types may elide deep terms; original source application
and matched-record/model identity are not certified by this audit. -/
run_cmd do
  for declaration in #[`Feit.E6OriginalFullActorModelR46.fullActorModel,
      `Feit.E6OriginalFullActorModelR46.original_full_actor_model,
      `Feit.E6AllCoversAffordedModelR46.original_all_covers_afforded] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6OriginalFullActorModelR46
feit_assert_module_axioms Feit.E6AllCoversAffordedModelR46
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalFullActorModelR46.original_full_actor_model
feit_assert_no_direct_conclusion_hypothesis Feit.E6AllCoversAffordedModelR46.original_all_covers_afforded
feit_report_type Feit.E6OriginalFullActorModelR46.original_full_actor_model
feit_report_type Feit.E6AllCoversAffordedModelR46.original_all_covers_afforded

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6OriginalFullActorModelR46, `Feit.E6AllCoversAffordedModelR46] do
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
