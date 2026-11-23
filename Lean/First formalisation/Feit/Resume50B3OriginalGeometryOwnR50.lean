import Feit.AxiomGate
import Feit.B3OriginalCliffordFieldSquareR50
import Feit.B3OriginalQ3NonsquareActorR50

/-! New-only original Clifford/vector field square. The precise same-model
geometric applicability remains in the separate source attachment. The
limited direct-conclusion guard is not a semantic source-applicability proof.
Printed reports may elide; the selected serialized checks and module axiom
gate inspect the stored declarations. No old parent proof is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3OriginalCliffordFieldSquareR50.original_field_square,
    `Feit.B3OriginalQ3NonsquareActorR50.q3_parameters,
    `Feit.B3OriginalQ3NonsquareActorR50.negative_class_ne_one,
    `Feit.B3OriginalQ3NonsquareActorR50.original_scaling_not_in_kernel,
    `Feit.B3OriginalQ3NonsquareActorR50.negativeHyperbolic,
    `Feit.B3OriginalQ3NonsquareActorR50.original_actor_commutes] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3OriginalCliffordFieldSquareR50
feit_assert_module_axioms Feit.B3OriginalQ3NonsquareActorR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalCliffordFieldSquareR50.original_field_square
feit_report_type Feit.B3OriginalCliffordFieldSquareR50.original_field_square

feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalQ3NonsquareActorR50.original_scaling_not_in_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalQ3NonsquareActorR50.original_actor_commutes
feit_report_type Feit.B3OriginalQ3NonsquareActorR50.original_scaling_not_in_kernel
feit_report_type Feit.B3OriginalQ3NonsquareActorR50.original_actor_commutes
#print Feit.B3OriginalQ3NonsquareActorR50.negativeHyperbolic

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3OriginalCliffordFieldSquareR50, `Feit.B3OriginalQ3NonsquareActorR50] do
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
