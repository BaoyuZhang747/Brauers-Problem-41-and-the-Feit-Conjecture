import Feit.AxiomGate
import Feit.BKNTOriginalCochainLiftR51
import Feit.BKNTOriginalIntertwinerDescentR51

/-! First focused audit of the two new original BKNT descent steps.
The retained finite-cochain and Schur proofs are imported without replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.BKNTOriginalCochainLiftR51.exists_same_cyclotomic_cochain,
    `Feit.BKNTOriginalIntertwinerDescentR51.exists_same_cochain_intertwiner_over] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.BKNTOriginalCochainLiftR51
feit_assert_module_axioms Feit.BKNTOriginalIntertwinerDescentR51
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalCochainLiftR51.exists_same_cyclotomic_cochain
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalIntertwinerDescentR51.exists_same_cochain_intertwiner_over
feit_report_type Feit.BKNTOriginalCochainLiftR51.exists_same_cyclotomic_cochain
feit_report_type Feit.BKNTOriginalIntertwinerDescentR51.exists_same_cochain_intertwiner_over

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.BKNTOriginalCochainLiftR51, `Feit.BKNTOriginalIntertwinerDescentR51] do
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
