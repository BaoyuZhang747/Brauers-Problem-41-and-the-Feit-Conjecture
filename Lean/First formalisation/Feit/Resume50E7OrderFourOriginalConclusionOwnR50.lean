import Feit.AxiomGate
import Feit.E7OrderFourOriginalSourceConclusionR50

/-! First new-only audit of the same-object original order-four conclusion.
One stored theorem, one module gate/inventory, one limited direct-conclusion
control and one qualified20k type report. The exact original split/twisted
families, canonical geometry, preferred uniform rows, direct CE and scalar
choice remain separately reviewed source applications. The three preceding
new modules and all retained R46 audits are reused without replay. This audit
does not alone certify original applicability or whole publication. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7OrderFourOriginalSourceConclusionR50.original_order_four_from_original_sources] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderFourOriginalSourceConclusionR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalSourceConclusionR50.original_order_four_from_original_sources
feit_report_type Feit.E7OrderFourOriginalSourceConclusionR50.original_order_four_from_original_sources

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderFourOriginalSourceConclusionR50] do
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
