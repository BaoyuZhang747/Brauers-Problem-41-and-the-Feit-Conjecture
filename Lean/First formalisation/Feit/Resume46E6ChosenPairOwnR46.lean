import Feit.AxiomGate
import Feit.ImportedAlgebraicGeometryIdealSheafFunctorialR46
import Feit.E6O7PositiveLeviImageR45
import Feit.E6O7OriginalOperatorCoordinatesR45
import Feit.E6O7PositiveParameterPairR46
import Feit.E6O8ChosenOperatorConclusionR46
import Feit.E6O8PositivePairConclusionR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Five new chosen-Levi/pair connection modules and one exact upstream
shim only. Seven selected
serialized type/value checks, six limited direct-premise controls, five
qualified public type reports and six module inventories. No prior
mathematical module or audit is replayed. Precise original source
applicability and complete manuscript route coverage remain separate. -/

run_cmd do
  for declaration in #[`Feit.E6O7PositiveLeviImageR45.positive_source_image,
      `Feit.E6O7PositiveLeviImageR45.levi_mem_of_positive_square,
      `Feit.E6O7OriginalOperatorCoordinatesR45.originalOperator,
      `Feit.E6O7OriginalOperatorCoordinatesR45.original_signed_unique,
      `Feit.E6O7PositiveParameterPairR46.original_parameter_pair_words,
      `Feit.E6O8ChosenOperatorConclusionR46.exists_original_realization,
      `Feit.E6O8PositivePairConclusionR46.exists_original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ImportedAlgebraicGeometryIdealSheafFunctorialR46
feit_assert_module_axioms Feit.E6O7PositiveLeviImageR45
feit_assert_module_axioms Feit.E6O7OriginalOperatorCoordinatesR45
feit_assert_module_axioms Feit.E6O7PositiveParameterPairR46
feit_assert_module_axioms Feit.E6O8ChosenOperatorConclusionR46
feit_assert_module_axioms Feit.E6O8PositivePairConclusionR46

feit_assert_no_direct_conclusion_hypothesis Feit.E6O7PositiveLeviImageR45.positive_source_image
feit_assert_no_direct_conclusion_hypothesis Feit.E6O7PositiveLeviImageR45.levi_mem_of_positive_square
feit_assert_no_direct_conclusion_hypothesis Feit.E6O7OriginalOperatorCoordinatesR45.original_signed_unique
feit_assert_no_direct_conclusion_hypothesis Feit.E6O7PositiveParameterPairR46.original_parameter_pair_words
feit_assert_no_direct_conclusion_hypothesis Feit.E6O8ChosenOperatorConclusionR46.exists_original_realization
feit_assert_no_direct_conclusion_hypothesis Feit.E6O8PositivePairConclusionR46.exists_original_realization

feit_report_type Feit.E6O7PositiveLeviImageR45.positive_source_image
feit_report_type Feit.E6O7OriginalOperatorCoordinatesR45.original_signed_unique
feit_report_type Feit.E6O7PositiveParameterPairR46.original_parameter_pair_words
feit_report_type Feit.E6O8ChosenOperatorConclusionR46.exists_original_realization
feit_report_type Feit.E6O8PositivePairConclusionR46.exists_original_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ImportedAlgebraicGeometryIdealSheafFunctorialR46,
      `Feit.E6O7PositiveLeviImageR45,
      `Feit.E6O7OriginalOperatorCoordinatesR45,
      `Feit.E6O7PositiveParameterPairR46,
      `Feit.E6O8ChosenOperatorConclusionR46,
      `Feit.E6O8PositivePairConclusionR46] do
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
