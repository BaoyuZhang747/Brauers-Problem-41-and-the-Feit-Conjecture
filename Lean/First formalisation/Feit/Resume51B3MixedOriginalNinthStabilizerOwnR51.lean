import Feit.AxiomGate
import Feit.B3MixedOriginalNinthStabilizerR51

/-! First new-only exact stabilizer return audit. No previous cohort is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3MixedOriginalNinthStabilizerR51.original_stabilizer_top,
    `Feit.B3MixedOriginalNinthStabilizerR51.original_ninth_at_stabilizer] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3MixedOriginalNinthStabilizerR51
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalNinthStabilizerR51.original_stabilizer_top
feit_report_type Feit.B3MixedOriginalNinthStabilizerR51.original_stabilizer_top
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalNinthStabilizerR51.original_ninth_at_stabilizer
feit_report_type Feit.B3MixedOriginalNinthStabilizerR51.original_ninth_at_stabilizer

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.B3MixedOriginalNinthStabilizerR51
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
