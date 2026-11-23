import Feit.AxiomGate
import Feit.E7OriginalQuotientBasicSetR50

/-! First new-only quotient-basic-set consumer audit. Five serialized
values (two structural map/block definitions), one module gate/inventory,
three limited direct-conclusion controls and five qualified20k type reports.
Exact published inflation correspondences and original source application
remain separate. No earlier lattice, central-sign or stable-basis audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E7OriginalQuotientBasicSetR50.basis_of_inflation,
      `Feit.E7OriginalQuotientBasicSetR50.primeRegularMap,
      `Feit.E7OriginalQuotientBasicSetR50.sourceBlocks,
      `Feit.E7OriginalQuotientBasicSetR50.original_quotient_basic_set,
      `Feit.E7OriginalQuotientBasicSetR50.original_quotient_block_basis] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OriginalQuotientBasicSetR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalQuotientBasicSetR50.basis_of_inflation
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalQuotientBasicSetR50.original_quotient_basic_set
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalQuotientBasicSetR50.original_quotient_block_basis
feit_report_type Feit.E7OriginalQuotientBasicSetR50.basis_of_inflation
feit_report_type Feit.E7OriginalQuotientBasicSetR50.primeRegularMap
feit_report_type Feit.E7OriginalQuotientBasicSetR50.sourceBlocks
feit_report_type Feit.E7OriginalQuotientBasicSetR50.original_quotient_basic_set
feit_report_type Feit.E7OriginalQuotientBasicSetR50.original_quotient_block_basis

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OriginalQuotientBasicSetR50] do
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
