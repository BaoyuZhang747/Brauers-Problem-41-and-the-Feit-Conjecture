import Feit.AxiomGate
import Feit.BKNTOriginalReturnFactorR51

/-! First focused audit of the three new original BKNT factor-return deductions.
The retained cochain and descent audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.BKNTOriginalReturnFactorR51.coboundary_of_two_systems,
    `Feit.BKNTOriginalReturnFactorR51.quotient_coboundary_of_two_systems,
    `Feit.BKNTOriginalReturnFactorR51.exists_same_cyclotomic_return] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.BKNTOriginalReturnFactorR51
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalReturnFactorR51.coboundary_of_two_systems
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalReturnFactorR51.quotient_coboundary_of_two_systems
feit_assert_no_direct_conclusion_hypothesis Feit.BKNTOriginalReturnFactorR51.exists_same_cyclotomic_return
feit_report_type Feit.BKNTOriginalReturnFactorR51.coboundary_of_two_systems
feit_report_type Feit.BKNTOriginalReturnFactorR51.quotient_coboundary_of_two_systems
feit_report_type Feit.BKNTOriginalReturnFactorR51.exists_same_cyclotomic_return

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.BKNTOriginalReturnFactorR51] do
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
