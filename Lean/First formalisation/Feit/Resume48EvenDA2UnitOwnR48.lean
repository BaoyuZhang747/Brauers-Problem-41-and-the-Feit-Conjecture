import Feit.AxiomGate
import Feit.EvenDOriginalA2ProjectedVirtualR47
import Feit.EvenDOriginalA2UnitVirtualR48
import Feit.EvenDOriginalA2UnitMatchedR48

/-! Focused new-only serialized audit. Raw geometric/source applicability
is checked independently and is not certified by these syntactic controls.
Intermediate Branch records contain constructed outputs; original callers
must construct those outputs internally. Printed elisions remain qualified. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalA2ProjectedVirtualR47.exists_original_projected_virtual,
    `Feit.EvenDOriginalA2UnitVirtualR48.exists_original_unit_virtual,
    `Feit.EvenDOriginalA2UnitMatchedR48.original_unit_full_stabilizer_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalA2ProjectedVirtualR47
feit_assert_module_axioms Feit.EvenDOriginalA2UnitVirtualR48
feit_assert_module_axioms Feit.EvenDOriginalA2UnitMatchedR48
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA2ProjectedVirtualR47.exists_original_projected_virtual
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA2UnitVirtualR48.exists_original_unit_virtual
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalA2UnitMatchedR48.original_unit_full_stabilizer_matched
feit_report_type Feit.EvenDOriginalA2ProjectedVirtualR47.exists_original_projected_virtual
feit_report_type Feit.EvenDOriginalA2UnitVirtualR48.exists_original_unit_virtual
feit_report_type Feit.EvenDOriginalA2UnitMatchedR48.original_unit_full_stabilizer_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalA2ProjectedVirtualR47, `Feit.EvenDOriginalA2UnitVirtualR48, `Feit.EvenDOriginalA2UnitMatchedR48] do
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
