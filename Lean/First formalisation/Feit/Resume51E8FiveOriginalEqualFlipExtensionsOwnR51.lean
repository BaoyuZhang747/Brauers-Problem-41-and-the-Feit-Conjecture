import Feit.AxiomGate
import Feit.E8FiveOriginalEqualFlipExtensionsR51

/-! First new-only audit of the original equal-label rational tensor-flip extension. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E8FiveOriginalEqualFlipExtensionsR51.matrixEmbedding,
      `Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit,
      `Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit_rational,
      `Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit_sq,
      `Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit_period,
      `Feit.E8FiveOriginalEqualFlipExtensionsR51.equal_component_innerness,
      `Feit.E8FiveOriginalEqualFlipExtensionsR51.original_equal_flip_extensions] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8FiveOriginalEqualFlipExtensionsR51
feit_report_type Feit.E8FiveOriginalEqualFlipExtensionsR51.matrixEmbedding
feit_report_type Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit_rational
feit_report_type Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit_rational
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit_sq
feit_report_type Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit_sq
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit_period
feit_report_type Feit.E8FiveOriginalEqualFlipExtensionsR51.flipUnit_period
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalEqualFlipExtensionsR51.equal_component_innerness
feit_report_type Feit.E8FiveOriginalEqualFlipExtensionsR51.equal_component_innerness
feit_assert_no_direct_conclusion_hypothesis Feit.E8FiveOriginalEqualFlipExtensionsR51.original_equal_flip_extensions
feit_report_type Feit.E8FiveOriginalEqualFlipExtensionsR51.original_equal_flip_extensions
#print Feit.E8FiveOriginalEqualFlipExtensionsR51.original_equal_flip_extensions

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8FiveOriginalEqualFlipExtensionsR51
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
