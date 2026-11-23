import Feit.AxiomGate
import Feit.E7MixedOriginalCanonicalActorR50

/-! New-only canonical original field actor audit. Retained action and cyclic
coordinates are reused without replay. Faithfulness is the precise original
structural input; no whole mixed conclusion is asserted here. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  let declarations := #[`Feit.E7MixedOriginalCanonicalActorR50.derived_stable,
    `Feit.E7MixedOriginalCanonicalActorR50.phiS,
    `Feit.E7MixedOriginalCanonicalActorR50.phiS_val,
    `Feit.E7MixedOriginalCanonicalActorR50.original_generator_square,
    `Feit.E7MixedOriginalCanonicalActorR50.original_action_generator,
    `Feit.E7MixedOriginalCanonicalActorR50.original_restricted_order]
  for declaration in declarations do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalCanonicalActorR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCanonicalActorR50.original_restricted_order
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCanonicalActorR50.original_action_generator
feit_report_type Feit.E7MixedOriginalCanonicalActorR50.original_action_generator
feit_report_type Feit.E7MixedOriginalCanonicalActorR50.original_restricted_order
#print Feit.E7MixedOriginalCanonicalActorR50.phiS

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E7MixedOriginalCanonicalActorR50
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
