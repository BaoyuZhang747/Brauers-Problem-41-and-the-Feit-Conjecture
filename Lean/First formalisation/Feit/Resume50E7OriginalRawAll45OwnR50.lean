import Feit.AxiomGate
import Feit.E7OrderSixOriginalCentralSixthR50
import Feit.E7OrderSixOriginalUniformSourceR50
import Feit.E7OrderSixOriginalRawAll45R50
import Feit.E7OrderSixOriginalScalarPositiveR50
import Feit.E7OrderSixOriginalScalarAll45R50
import Feit.E7OrderSixOriginalComponentProjectionR50

/-! First new-only audit of the original central coordinate, same-J uniform
source, and raw all45 connection. Twenty-two selected values (five structural
definitions), two Source/constructor type checks, seventeen limited controls and
qualified20k reports, six module gates and full inventories. The scalar-positive deduction, final raw-scalar caller and exact component product-row calculation join this first cohort. Exact parents
must all be actual first. Original root coordinates, uniform covariance and
all retained original geometry/source applications remain separately reviewed.
No prior geometry, prime source or all45 audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7OrderSixOriginalCentralSixthR50.originalVector,
    `Feit.E7OrderSixOriginalCentralSixthR50.halfDifference,
    `Feit.E7OrderSixOriginalCentralSixthR50.original_parity,
    `Feit.E7OrderSixOriginalCentralSixthR50.coordinates,
    `Feit.E7OrderSixOriginalCentralSixthR50.original_coordinate_sixth,
    `Feit.E7OrderSixOriginalCentralSixthR50.original_torus_sixth,
    `Feit.E7OrderSixOriginalCentralSixthR50.primitive_twelve_sixth,
    `Feit.E7OrderSixOriginalCentralSixthR50.original_central_sixth,
    `Feit.E7OrderSixOriginalUniformSourceR50.original_opposition_label,
    `Feit.E7OrderSixOriginalUniformSourceR50.original_field_label,
    `Feit.E7OrderSixOriginalUniformSourceR50.original_opposition_projection,
    `Feit.E7OrderSixOriginalUniformSourceR50.original_field_projection,
    `Feit.E7OrderSixOriginalRawAll45R50.original_faithful_all45_from_raw_source,
    `Feit.E7OrderSixOriginalScalarPositiveR50.scalar_half_power,
    `Feit.E7OrderSixOriginalScalarPositiveR50.scalar_positive_power,
    `Feit.E7OrderSixOriginalScalarPositiveR50.original_scalar_positive,
    `Feit.E7OrderSixOriginalScalarAll45R50.original_faithful_all45_from_raw_scalar_source,
    `Feit.E7OrderSixOriginalComponentProjectionR50.fixedRow,
    `Feit.E7OrderSixOriginalComponentProjectionR50.swapCoordinates,
    `Feit.E7OrderSixOriginalComponentProjectionR50.fixedRow_swap,
    `Feit.E7OrderSixOriginalComponentProjectionR50.original_fixed_component_projection,
    `Feit.E7OrderSixOriginalComponentProjectionR50.original_swapped_component_label] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

run_cmd do
  for declaration in #[`Feit.E7OrderSixOriginalUniformSourceR50.Source,
      `Feit.E7OrderSixOriginalUniformSourceR50.Source.mk] do
    let info ← getConstInfo declaration
    logInfo m!"FEIT_SOURCE_TYPE {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
      throwError "Source type contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalCentralSixthR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalCentralSixthR50.original_parity
feit_report_type Feit.E7OrderSixOriginalCentralSixthR50.original_parity
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalCentralSixthR50.original_coordinate_sixth
feit_report_type Feit.E7OrderSixOriginalCentralSixthR50.original_coordinate_sixth
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalCentralSixthR50.original_torus_sixth
feit_report_type Feit.E7OrderSixOriginalCentralSixthR50.original_torus_sixth
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalCentralSixthR50.primitive_twelve_sixth
feit_report_type Feit.E7OrderSixOriginalCentralSixthR50.primitive_twelve_sixth
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalCentralSixthR50.original_central_sixth
feit_report_type Feit.E7OrderSixOriginalCentralSixthR50.original_central_sixth
feit_assert_module_axioms Feit.E7OrderSixOriginalUniformSourceR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalUniformSourceR50.original_opposition_label
feit_report_type Feit.E7OrderSixOriginalUniformSourceR50.original_opposition_label
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalUniformSourceR50.original_field_label
feit_report_type Feit.E7OrderSixOriginalUniformSourceR50.original_field_label
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalUniformSourceR50.original_opposition_projection
feit_report_type Feit.E7OrderSixOriginalUniformSourceR50.original_opposition_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalUniformSourceR50.original_field_projection
feit_report_type Feit.E7OrderSixOriginalUniformSourceR50.original_field_projection
feit_assert_module_axioms Feit.E7OrderSixOriginalRawAll45R50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalRawAll45R50.original_faithful_all45_from_raw_source
feit_report_type Feit.E7OrderSixOriginalRawAll45R50.original_faithful_all45_from_raw_source

feit_assert_module_axioms Feit.E7OrderSixOriginalScalarPositiveR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalScalarPositiveR50.scalar_half_power
feit_report_type Feit.E7OrderSixOriginalScalarPositiveR50.scalar_half_power
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalScalarPositiveR50.scalar_positive_power
feit_report_type Feit.E7OrderSixOriginalScalarPositiveR50.scalar_positive_power
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalScalarPositiveR50.original_scalar_positive
feit_report_type Feit.E7OrderSixOriginalScalarPositiveR50.original_scalar_positive
feit_assert_module_axioms Feit.E7OrderSixOriginalScalarAll45R50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalScalarAll45R50.original_faithful_all45_from_raw_scalar_source
feit_report_type Feit.E7OrderSixOriginalScalarAll45R50.original_faithful_all45_from_raw_scalar_source

feit_assert_module_axioms Feit.E7OrderSixOriginalComponentProjectionR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalComponentProjectionR50.fixedRow_swap
feit_report_type Feit.E7OrderSixOriginalComponentProjectionR50.fixedRow_swap
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalComponentProjectionR50.original_fixed_component_projection
feit_report_type Feit.E7OrderSixOriginalComponentProjectionR50.original_fixed_component_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalComponentProjectionR50.original_swapped_component_label
feit_report_type Feit.E7OrderSixOriginalComponentProjectionR50.original_swapped_component_label

run_cmd do
  let environment ← getEnv
  for moduleName in #[
      `Feit.E7OrderSixOriginalCentralSixthR50,
      `Feit.E7OrderSixOriginalUniformSourceR50,
      `Feit.E7OrderSixOriginalRawAll45R50,
      `Feit.E7OrderSixOriginalScalarPositiveR50,
      `Feit.E7OrderSixOriginalScalarAll45R50,
      `Feit.E7OrderSixOriginalComponentProjectionR50] do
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
