import Feit.AxiomGate
import Feit.TypeAMixedTraceReuseR46
import Feit.TypeALinearNoGraphRawInputR46
import Feit.TypeAUnitaryNoGraphRawInputR46
import Feit.TypeALinearMixedRawInputR45
import Feit.TypeAUnitaryMixedRawInputR46
import Feit.TypeALinearOriginalConclusionR46
import Feit.TypeAUnitaryOriginalConclusionR46

/-! Seven new source-package/allcases/reuse modules only. Fourteen serialized
checks, six limited direct-conclusion controls, two qualified full-type reports,
seven axiom gates and inventories. The six trace aliases add no independent
mathematical result. Raw source applicability is not proved by these syntactic
checks. Printed types may elide deep terms. The older nine mixed/standard
modules already passed their separate audit and are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TypeAMixedTraceReuseR46.Linear.normalTrace, `Feit.TypeAMixedTraceReuseR46.Linear.varyingTrace, `Feit.TypeAMixedTraceReuseR46.Linear.ordinaryTrace, `Feit.TypeAMixedTraceReuseR46.Unitary.normalTrace, `Feit.TypeAMixedTraceReuseR46.Unitary.varyingTrace, `Feit.TypeAMixedTraceReuseR46.Unitary.ordinaryTrace, `Feit.TypeALinearNoGraphRawInputR46.original_matched_of_input, `Feit.TypeAUnitaryNoGraphRawInputR46.original_matched_of_input, `Feit.TypeALinearMixedRawInputR45.original_matched_of_input, `Feit.TypeAUnitaryMixedRawInputR46.original_matched_of_input, `Feit.TypeALinearOriginalConclusionR46.original_conclusion, `Feit.TypeAUnitaryOriginalConclusionR46.original_conclusion, `Feit.TypeALinearOriginalConclusionR46.ProperLeviSource, `Feit.TypeAUnitaryOriginalConclusionR46.ProperLeviSource] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TypeAMixedTraceReuseR46
feit_assert_module_axioms Feit.TypeALinearNoGraphRawInputR46
feit_assert_module_axioms Feit.TypeAUnitaryNoGraphRawInputR46
feit_assert_module_axioms Feit.TypeALinearMixedRawInputR45
feit_assert_module_axioms Feit.TypeAUnitaryMixedRawInputR46
feit_assert_module_axioms Feit.TypeALinearOriginalConclusionR46
feit_assert_module_axioms Feit.TypeAUnitaryOriginalConclusionR46

feit_assert_no_direct_conclusion_hypothesis Feit.TypeALinearNoGraphRawInputR46.original_matched_of_input
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAUnitaryNoGraphRawInputR46.original_matched_of_input
feit_assert_no_direct_conclusion_hypothesis Feit.TypeALinearMixedRawInputR45.original_matched_of_input
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAUnitaryMixedRawInputR46.original_matched_of_input
feit_assert_no_direct_conclusion_hypothesis Feit.TypeALinearOriginalConclusionR46.original_conclusion
feit_assert_no_direct_conclusion_hypothesis Feit.TypeAUnitaryOriginalConclusionR46.original_conclusion

feit_report_type Feit.TypeALinearOriginalConclusionR46.original_conclusion
feit_report_type Feit.TypeAUnitaryOriginalConclusionR46.original_conclusion

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TypeAMixedTraceReuseR46, `Feit.TypeALinearNoGraphRawInputR46, `Feit.TypeAUnitaryNoGraphRawInputR46, `Feit.TypeALinearMixedRawInputR45, `Feit.TypeAUnitaryMixedRawInputR46, `Feit.TypeALinearOriginalConclusionR46, `Feit.TypeAUnitaryOriginalConclusionR46] do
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
