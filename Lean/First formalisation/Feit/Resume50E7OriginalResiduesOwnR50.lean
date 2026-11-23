import Feit.AxiomGate
import Feit.E7OrderSixOriginalResiduesR50

/-! New-only arithmetic dispatch audit. Four exact theorem values,
four limited direct-conclusion controls, one module gate/inventory and
four qualified20k type reports. This proves q=p^f residue/parity dispatch;
actual rational-form and same-character geometry application remain separate.
No earlier selected-power or branch audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E7OrderSixOriginalResiduesR50.square_residue,
      `Feit.E7OrderSixOriginalResiduesR50.even_power_residue,
      `Feit.E7OrderSixOriginalResiduesR50.odd_power_residue,
      `Feit.E7OrderSixOriginalResiduesR50.original_residue_branches] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalResiduesR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalResiduesR50.square_residue
feit_report_type Feit.E7OrderSixOriginalResiduesR50.square_residue
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalResiduesR50.even_power_residue
feit_report_type Feit.E7OrderSixOriginalResiduesR50.even_power_residue
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalResiduesR50.odd_power_residue
feit_report_type Feit.E7OrderSixOriginalResiduesR50.odd_power_residue
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalResiduesR50.original_residue_branches
feit_report_type Feit.E7OrderSixOriginalResiduesR50.original_residue_branches

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderSixOriginalResiduesR50] do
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
