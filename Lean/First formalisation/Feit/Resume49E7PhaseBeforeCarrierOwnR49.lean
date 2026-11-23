import Feit.AxiomGate
import Feit.E7MixedOriginalPhaseBeforeCarrierR49

/-! New-only quantifier-order audit. The retained exponent-selection and
given-phase proofs are reused, not replayed. Original upper applicability
and whole mixed assembly remain separate from this exact connection. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  let declaration := `Feit.E7MixedOriginalPhaseBeforeCarrierR49.exists_original_phase_before_carrier
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
    throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalPhaseBeforeCarrierR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalPhaseBeforeCarrierR49.exists_original_phase_before_carrier
feit_report_type Feit.E7MixedOriginalPhaseBeforeCarrierR49.exists_original_phase_before_carrier

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E7MixedOriginalPhaseBeforeCarrierR49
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
