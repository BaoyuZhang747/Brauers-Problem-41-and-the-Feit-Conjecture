import Feit.AxiomGate
import Feit.TrialityOriginalNormalizerCoordinatesR49

/-! New-only audit of the exact coordinate-action substitution in the same
original T1-to-T2 full-stabilizer caller. No actual parent audit is replayed.
Original coordinate/geometry/finite-Levi application remains separate;
limited direct controls are syntactic and printed types are bounded. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityOriginalNormalizerCoordinatesR49.original_coprime_from_theta_coordinates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalNormalizerCoordinatesR49
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalNormalizerCoordinatesR49.original_coprime_from_theta_coordinates
feit_report_type Feit.TrialityOriginalNormalizerCoordinatesR49.original_coprime_from_theta_coordinates

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalNormalizerCoordinatesR49] do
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
