import Feit.AxiomGate
import Feit.E7OriginalQuotientRegularR50

/-! First new-only prime-regular quotient attachment audit. Three serialized
values, three limited direct controls, one module gate/inventory and three
qualified20k type reports. Exact same-series CE/Navarro correspondence remains
a source application; no earlier quotient-basis or CRT audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E7OriginalQuotientRegularR50.primeRegularMap_surjective,
      `Feit.E7OriginalQuotientRegularR50.original_quotient_basic_set_of_surjective,
      `Feit.E7OriginalQuotientRegularR50.original_quotient_block_basis_of_surjective] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OriginalQuotientRegularR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalQuotientRegularR50.primeRegularMap_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalQuotientRegularR50.original_quotient_basic_set_of_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalQuotientRegularR50.original_quotient_block_basis_of_surjective
feit_report_type Feit.E7OriginalQuotientRegularR50.primeRegularMap_surjective
feit_report_type Feit.E7OriginalQuotientRegularR50.original_quotient_basic_set_of_surjective
feit_report_type Feit.E7OriginalQuotientRegularR50.original_quotient_block_basis_of_surjective

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OriginalQuotientRegularR50] do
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
