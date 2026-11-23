import Feit.AxiomGate
import Feit.HigherBPairedPrimeProductLineR54

/-! First new-only audit of the actual higher-B prime product line.
All declarations are inventoried; all thirteen stored expressions are checked.
The seven mathematical theorems have direct-conclusion controls. Retained
parents are only imported; any printed elisions must remain explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.HigherBPairedPrimeProductLineR54.pairMap,
      `Feit.HigherBPairedPrimeProductLineR54.pairMap_injective,
      `Feit.HigherBPairedPrimeProductLineR54.pairMap_center,
      `Feit.HigherBPairedPrimeProductLineR54.Factors,
      `Feit.HigherBPairedPrimeProductLineR54.factorsMap,
      `Feit.HigherBPairedPrimeProductLineR54.factorsMap_injective,
      `Feit.HigherBPairedPrimeProductLineR54.factorsMap_center,
      `Feit.HigherBPairedPrimeProductLineR54.centralProduct,
      `Feit.HigherBPairedPrimeProductLineR54.centralProduct_injective,
      `Feit.HigherBPairedPrimeProductLineR54.centralProduct_proper,
      `Feit.HigherBPairedPrimeProductLineR54.torusGenerator,
      `Feit.HigherBPairedPrimeProductLineR54.rootGenerator,
      `Feit.HigherBPairedPrimeProductLineR54.original_product_line] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBPairedPrimeProductLineR54
feit_report_type Feit.HigherBPairedPrimeProductLineR54.pairMap
#print Feit.HigherBPairedPrimeProductLineR54.pairMap
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedPrimeProductLineR54.pairMap_injective
feit_report_type Feit.HigherBPairedPrimeProductLineR54.pairMap_injective
#print Feit.HigherBPairedPrimeProductLineR54.pairMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedPrimeProductLineR54.pairMap_center
feit_report_type Feit.HigherBPairedPrimeProductLineR54.pairMap_center
#print Feit.HigherBPairedPrimeProductLineR54.pairMap_center
feit_report_type Feit.HigherBPairedPrimeProductLineR54.Factors
#print Feit.HigherBPairedPrimeProductLineR54.Factors
feit_report_type Feit.HigherBPairedPrimeProductLineR54.factorsMap
#print Feit.HigherBPairedPrimeProductLineR54.factorsMap
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedPrimeProductLineR54.factorsMap_injective
feit_report_type Feit.HigherBPairedPrimeProductLineR54.factorsMap_injective
#print Feit.HigherBPairedPrimeProductLineR54.factorsMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedPrimeProductLineR54.factorsMap_center
feit_report_type Feit.HigherBPairedPrimeProductLineR54.factorsMap_center
#print Feit.HigherBPairedPrimeProductLineR54.factorsMap_center
feit_report_type Feit.HigherBPairedPrimeProductLineR54.centralProduct
#print Feit.HigherBPairedPrimeProductLineR54.centralProduct
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedPrimeProductLineR54.centralProduct_injective
feit_report_type Feit.HigherBPairedPrimeProductLineR54.centralProduct_injective
#print Feit.HigherBPairedPrimeProductLineR54.centralProduct_injective
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedPrimeProductLineR54.centralProduct_proper
feit_report_type Feit.HigherBPairedPrimeProductLineR54.centralProduct_proper
#print Feit.HigherBPairedPrimeProductLineR54.centralProduct_proper
feit_report_type Feit.HigherBPairedPrimeProductLineR54.torusGenerator
#print Feit.HigherBPairedPrimeProductLineR54.torusGenerator
feit_report_type Feit.HigherBPairedPrimeProductLineR54.rootGenerator
#print Feit.HigherBPairedPrimeProductLineR54.rootGenerator
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedPrimeProductLineR54.original_product_line
feit_report_type Feit.HigherBPairedPrimeProductLineR54.original_product_line
#print Feit.HigherBPairedPrimeProductLineR54.original_product_line

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.HigherBPairedPrimeProductLineR54
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Inventory type contains placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Inventory value contains placeholder: {declaration}"
