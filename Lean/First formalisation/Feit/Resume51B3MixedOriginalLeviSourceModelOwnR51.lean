import Feit.AxiomGate
import Feit.B3MixedOriginalLeviSourceModelR51

/-! First new-only audit of the actual regular K-model pulled back through
its original parabolic-by-field projection. No earlier model/audit replay.
Exact actual mathematical parent is required before this first audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
run_cmd do
  let declaration := `Feit.B3MixedOriginalLeviSourceModelR51.exists_original_levi_source_model
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
    throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3MixedOriginalLeviSourceModelR51
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalLeviSourceModelR51.exists_original_levi_source_model
feit_report_type Feit.B3MixedOriginalLeviSourceModelR51.exists_original_levi_source_model

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.B3MixedOriginalLeviSourceModelR51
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
