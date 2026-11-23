import Feit.AxiomGate
import Feit.E7MixedOriginalGenericPhaseR49

/-! New-only original generic-proposition wiring audit. The retained phase,
field proposition, and cyclic quotient proofs are reused, not replayed.
Original proposition applicability and whole assembly remain separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  let declaration := `Feit.E7MixedOriginalGenericPhaseR49.exists_original_generic_phase
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
    throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalGenericPhaseR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalGenericPhaseR49.exists_original_generic_phase
feit_report_type Feit.E7MixedOriginalGenericPhaseR49.exists_original_generic_phase

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E7MixedOriginalGenericPhaseR49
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
