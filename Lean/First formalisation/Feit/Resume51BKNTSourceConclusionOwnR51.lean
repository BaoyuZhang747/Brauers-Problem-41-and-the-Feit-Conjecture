import Feit.AxiomGate
import Feit.BKNTOriginalSourceConclusionR51

/-! First focused audit of the final original BKNT source conclusion.
Only four new stored exports are selected; no retained audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.BKNTOriginalSourceConclusionR51.original_full_realization,
    `Feit.BKNTOriginalSourceConclusionR51.original_outer_realization,
    `Feit.BKNTOriginalSourceConclusionR51.source_condition_of_certificates,
    `Feit.BKNTOriginalSourceConclusionR51.has_source_of_inductive_certificate] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.BKNTOriginalSourceConclusionR51
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalSourceConclusionR51.source_condition_of_certificates
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalSourceConclusionR51.has_source_of_inductive_certificate
feit_report_type Feit.BKNTOriginalSourceConclusionR51.original_full_realization
feit_report_type Feit.BKNTOriginalSourceConclusionR51.original_outer_realization
feit_report_type Feit.BKNTOriginalSourceConclusionR51.source_condition_of_certificates
feit_report_type Feit.BKNTOriginalSourceConclusionR51.has_source_of_inductive_certificate

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.BKNTOriginalSourceConclusionR51] do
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
