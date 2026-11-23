import Feit.AxiomGate
import Feit.B3FaithfulProductLineR43

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Only the new faithful C8 x Cp original subgroup and product line. -/

run_cmd do
  for declaration in #[`Feit.B3FaithfulProductLineR43.Factors, `Feit.B3FaithfulProductLineR43.productMap, `Feit.B3FaithfulProductLineR43.productMap_injective, `Feit.B3FaithfulProductLineR43.productMap_proper, `Feit.B3FaithfulProductLineR43.torusGenerator, `Feit.B3FaithfulProductLineR43.rootGenerator, `Feit.B3FaithfulProductLineR43.root_eight_fourth, `Feit.B3FaithfulProductLineR43.exists_original_product_line] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3FaithfulProductLineR43

feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulProductLineR43.Factors
feit_report_type Feit.B3FaithfulProductLineR43.Factors
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulProductLineR43.productMap
feit_report_type Feit.B3FaithfulProductLineR43.productMap
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulProductLineR43.productMap_injective
feit_report_type Feit.B3FaithfulProductLineR43.productMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulProductLineR43.productMap_proper
feit_report_type Feit.B3FaithfulProductLineR43.productMap_proper
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulProductLineR43.torusGenerator
feit_report_type Feit.B3FaithfulProductLineR43.torusGenerator
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulProductLineR43.rootGenerator
feit_report_type Feit.B3FaithfulProductLineR43.rootGenerator
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulProductLineR43.root_eight_fourth
feit_report_type Feit.B3FaithfulProductLineR43.root_eight_fourth
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulProductLineR43.exists_original_product_line
feit_report_type Feit.B3FaithfulProductLineR43.exists_original_product_line

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3FaithfulProductLineR43] do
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
