import Feit.AxiomGate
import Feit.E7MixedSameXReturnsR49
import Feit.E7MixedScalarCoverMatchedR49

/-! First new-only audit of the same-X common return and scalar cover
matched adapter. The adapter's return input is an intermediate native result,
not a cited source. Earlier matrix/trace/cover audits are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedSameXReturnsR49.exists_same_original_returns,
      `Feit.E7MixedScalarCoverMatchedR49.same_finite_cover_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedSameXReturnsR49
feit_assert_module_axioms Feit.E7MixedScalarCoverMatchedR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedSameXReturnsR49.exists_same_original_returns
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedScalarCoverMatchedR49.same_finite_cover_matched
feit_report_type Feit.E7MixedSameXReturnsR49.exists_same_original_returns
feit_report_type Feit.E7MixedScalarCoverMatchedR49.same_finite_cover_matched
#print Feit.E7MixedSameXReturnsR49.exists_same_original_returns
#print Feit.E7MixedScalarCoverMatchedR49.same_finite_cover_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedSameXReturnsR49, `Feit.E7MixedScalarCoverMatchedR49] do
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
