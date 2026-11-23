import Feit.AxiomGate
import Feit.E8CubicOriginalCosetReturnR51

/-! First new-only audit of the same-extension coset-return connection.
Earlier coset norm/residue audits are retained without replay. Installation
requires the exact mathematical parent to have actually passed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicOriginalCosetReturnR51.quotientCardNeZero,
    `Feit.E8CubicOriginalCosetReturnR51.returnRoot,
    `Feit.E8CubicOriginalCosetReturnR51.original_coset_scalar,
    `Feit.E8CubicOriginalCosetReturnR51.original_nontrivial_return_forces_centralizer,
    `Feit.E8CubicOriginalCosetReturnR51.original_return_primary_of_centralizers] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalCosetReturnR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCosetReturnR51.original_coset_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCosetReturnR51.original_nontrivial_return_forces_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalCosetReturnR51.original_return_primary_of_centralizers
feit_report_type Feit.E8CubicOriginalCosetReturnR51.quotientCardNeZero
feit_report_type Feit.E8CubicOriginalCosetReturnR51.returnRoot
feit_report_type Feit.E8CubicOriginalCosetReturnR51.original_coset_scalar
feit_report_type Feit.E8CubicOriginalCosetReturnR51.original_nontrivial_return_forces_centralizer
feit_report_type Feit.E8CubicOriginalCosetReturnR51.original_return_primary_of_centralizers

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalCosetReturnR51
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
