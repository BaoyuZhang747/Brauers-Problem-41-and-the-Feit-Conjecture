import Feit.AxiomGate
import Feit.E7FixedOriginalCoordinatesR50
import Feit.E7OrderSixOriginalFixedCanonicalR50
import Feit.E7OrderSixFixedSourceInvarianceR50
import Feit.E7OrderSixOriginalMixedAll45R50
import Feit.E7OriginalQuotientBasisSourceR50
import Feit.E7OrderSixOriginalBasisInvarianceR50
import Feit.E7OrderSixOriginalMixedBasisAll45R50
import Feit.E7OrderSixOriginalFixedBasisAll45R50

/-! First new-only original fixed/mixed branch source connection audit.
Eight modules,24 serialized values (6 structural definitions),2 Source/ctor
type checks,19 limited direct controls and9 qualified20k reports. Direct
adjoint CE and mixed kernel-two Navarro inputs are distinct. No earlier
all45/quotient/character/cover audit replay; no exact sqrt3 or whole faithful
branch coverage inferred. Bounded printed reports may elide large types. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E7FixedOriginalCoordinatesR50.derived,
      `Feit.E7FixedOriginalCoordinatesR50.adjointEquiv,
      `Feit.E7FixedOriginalCoordinatesR50.derivedEquiv,
      `Feit.E7FixedOriginalCoordinatesR50.inclusion_square,
      `Feit.E7FixedOriginalCoordinatesR50.field_square,
      `Feit.E7FixedOriginalCoordinatesR50.split_complement,
      `Feit.E7FixedOriginalCoordinatesR50.naturalAction,
      `Feit.E7FixedOriginalCoordinatesR50.derived_field_square,
      `Feit.E7FixedOriginalCoordinatesR50.derived_diagonal_square,
      `Feit.E7FixedOriginalCoordinatesR50.original_full_action,
      `Feit.E7FixedOriginalCoordinatesR50.original_centralizer,
      `Feit.E7FixedOriginalCoordinatesR50.modelCover,
      `Feit.E7FixedOriginalCoordinatesR50.cover_square,
      `Feit.E7FixedOriginalCoordinatesR50.derived_center,
      `Feit.E7OrderSixOriginalFixedCanonicalR50.original_fixed_nine_full,
      `Feit.E7OrderSixFixedSourceInvarianceR50.original_source_field_fixed,
      `Feit.E7OrderSixFixedSourceInvarianceR50.original_source_ambient_invariant,
      `Feit.E7OrderSixOriginalMixedAll45R50.original_mixed_all45,
      `Feit.E7OriginalQuotientBasisSourceR50.Source.mem_of_trace,
      `Feit.E7OriginalQuotientBasisSourceR50.Source.blockBasisOfTrace,
      `Feit.E7OrderSixOriginalBasisInvarianceR50.original_single_descended_invariant,
      `Feit.E7OrderSixOriginalBasisInvarianceR50.original_single_normal_invariant,
      `Feit.E7OrderSixOriginalMixedBasisAll45R50.original_mixed_all45_from_published_basis,
      `Feit.E7OrderSixOriginalFixedBasisAll45R50.original_fixed_all45_from_published_basis] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
  for declaration in #[
      `Feit.E7OriginalQuotientBasisSourceR50.Source,
      `Feit.E7OriginalQuotientBasisSourceR50.Source.mk] do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Source type contains a placeholder: {declaration}"
    logInfo m!"FEIT_INPUT_TYPE {declaration}: {info.type}"

feit_assert_module_axioms Feit.E7FixedOriginalCoordinatesR50
feit_assert_module_axioms Feit.E7OrderSixOriginalFixedCanonicalR50
feit_assert_module_axioms Feit.E7OrderSixFixedSourceInvarianceR50
feit_assert_module_axioms Feit.E7OrderSixOriginalMixedAll45R50
feit_assert_module_axioms Feit.E7OriginalQuotientBasisSourceR50
feit_assert_module_axioms Feit.E7OrderSixOriginalBasisInvarianceR50
feit_assert_module_axioms Feit.E7OrderSixOriginalMixedBasisAll45R50
feit_assert_module_axioms Feit.E7OrderSixOriginalFixedBasisAll45R50
feit_assert_no_direct_conclusion_hypothesis Feit.E7FixedOriginalCoordinatesR50.inclusion_square
feit_assert_no_direct_conclusion_hypothesis Feit.E7FixedOriginalCoordinatesR50.field_square
feit_assert_no_direct_conclusion_hypothesis Feit.E7FixedOriginalCoordinatesR50.split_complement
feit_assert_no_direct_conclusion_hypothesis Feit.E7FixedOriginalCoordinatesR50.derived_field_square
feit_assert_no_direct_conclusion_hypothesis Feit.E7FixedOriginalCoordinatesR50.derived_diagonal_square
feit_assert_no_direct_conclusion_hypothesis Feit.E7FixedOriginalCoordinatesR50.original_full_action
feit_assert_no_direct_conclusion_hypothesis Feit.E7FixedOriginalCoordinatesR50.original_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7FixedOriginalCoordinatesR50.cover_square
feit_assert_no_direct_conclusion_hypothesis Feit.E7FixedOriginalCoordinatesR50.derived_center
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFixedCanonicalR50.original_fixed_nine_full
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixFixedSourceInvarianceR50.original_source_field_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixFixedSourceInvarianceR50.original_source_ambient_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalMixedAll45R50.original_mixed_all45
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalQuotientBasisSourceR50.Source.mem_of_trace
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalQuotientBasisSourceR50.Source.blockBasisOfTrace
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalBasisInvarianceR50.original_single_descended_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalBasisInvarianceR50.original_single_normal_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalMixedBasisAll45R50.original_mixed_all45_from_published_basis
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalFixedBasisAll45R50.original_fixed_all45_from_published_basis
feit_report_type Feit.E7FixedOriginalCoordinatesR50.original_full_action
feit_report_type Feit.E7FixedOriginalCoordinatesR50.original_centralizer
feit_report_type Feit.E7OrderSixOriginalFixedCanonicalR50.original_fixed_nine_full
feit_report_type Feit.E7OrderSixFixedSourceInvarianceR50.original_source_ambient_invariant
feit_report_type Feit.E7OrderSixOriginalMixedAll45R50.original_mixed_all45
feit_report_type Feit.E7OriginalQuotientBasisSourceR50.Source.blockBasisOfTrace
feit_report_type Feit.E7OrderSixOriginalBasisInvarianceR50.original_single_normal_invariant
feit_report_type Feit.E7OrderSixOriginalMixedBasisAll45R50.original_mixed_all45_from_published_basis
feit_report_type Feit.E7OrderSixOriginalFixedBasisAll45R50.original_fixed_all45_from_published_basis

run_cmd do
  let environment ← getEnv
  for moduleName in #[
      `Feit.E7FixedOriginalCoordinatesR50,
      `Feit.E7OrderSixOriginalFixedCanonicalR50,
      `Feit.E7OrderSixFixedSourceInvarianceR50,
      `Feit.E7OrderSixOriginalMixedAll45R50,
      `Feit.E7OriginalQuotientBasisSourceR50,
      `Feit.E7OrderSixOriginalBasisInvarianceR50,
      `Feit.E7OrderSixOriginalMixedBasisAll45R50,
      `Feit.E7OrderSixOriginalFixedBasisAll45R50] do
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
