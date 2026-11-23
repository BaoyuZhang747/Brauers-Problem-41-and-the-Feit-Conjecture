import Feit.AxiomGate
import Feit.E7OrderSixOriginalNineUpperR48
import Feit.E7OrderSixOriginalRegularFieldBindingR48
import Feit.E7OrderSixOriginalNineUpperFieldR48
import Feit.E7OrderSixOriginalLowerLineR48
import Feit.E7OrderSixOriginalMatchedJoinR48

/-! New-only five-module audit for original faithful upper/K-field and
coordinate lower/final join. Source geometry and semantic applicability
remain separate. Direct controls are limited; all printed elisions must be
reported. No prior sixteen-module audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7OrderSixOriginalNineUpperR48.original_faithful_nine_upper,
    `Feit.E7OrderSixOriginalRegularFieldBindingR48.original_constructed_regular_field,
    `Feit.E7OrderSixOriginalNineUpperFieldR48.original_faithful_nine_regular_field,
    `Feit.E7OrderSixOriginalLowerLineR48.normalCoordinates,
    `Feit.E7OrderSixOriginalLowerLineR48.baseLine,
    `Feit.E7OrderSixOriginalLowerLineR48.baseLine_apply,
    `Feit.E7OrderSixOriginalLowerLineR48.normal_line_field,
    `Feit.E7OrderSixOriginalLowerLineR48.base_line_fixed,
    `Feit.E7OrderSixOriginalLowerLineR48.original_lower_line,
    `Feit.E7OrderSixOriginalMatchedJoinR48.same_constructed_pair_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalNineUpperR48
feit_assert_module_axioms Feit.E7OrderSixOriginalRegularFieldBindingR48
feit_assert_module_axioms Feit.E7OrderSixOriginalNineUpperFieldR48
feit_assert_module_axioms Feit.E7OrderSixOriginalLowerLineR48
feit_assert_module_axioms Feit.E7OrderSixOriginalMatchedJoinR48
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalNineUpperR48.original_faithful_nine_upper
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRegularFieldBindingR48.original_constructed_regular_field
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalNineUpperFieldR48.original_faithful_nine_regular_field
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerLineR48.baseLine_apply
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerLineR48.normal_line_field
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerLineR48.base_line_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalLowerLineR48.original_lower_line
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalMatchedJoinR48.same_constructed_pair_matched
feit_report_type Feit.E7OrderSixOriginalNineUpperR48.original_faithful_nine_upper
feit_report_type Feit.E7OrderSixOriginalRegularFieldBindingR48.original_constructed_regular_field
feit_report_type Feit.E7OrderSixOriginalNineUpperFieldR48.original_faithful_nine_regular_field
feit_report_type Feit.E7OrderSixOriginalLowerLineR48.original_lower_line
feit_report_type Feit.E7OrderSixOriginalMatchedJoinR48.same_constructed_pair_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.E7OrderSixOriginalNineUpperR48,
    `Feit.E7OrderSixOriginalRegularFieldBindingR48,
    `Feit.E7OrderSixOriginalNineUpperFieldR48,
    `Feit.E7OrderSixOriginalLowerLineR48,
    `Feit.E7OrderSixOriginalMatchedJoinR48] do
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
