import Feit.AxiomGate
import Feit.B3LinearOriginalShapeSourceR48
import Feit.B3LinearOriginalSixGeneratorsR48
import Feit.B3LinearOriginalSixFamilyR48
import Feit.B3LinearOriginalSixCensusR48
import Feit.B3LinearOriginalJordanSixR48
import Feit.B3LinearOriginalSixStabilizersR48

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

/-! New original six-family source cohort only. Admission requires all six
mathematical modules actual. Exact raw source applicability and final
field/lower matched joins remain separate; no whole B3 conclusion credit.
Direct controls are limited syntactic checks and bounded types may elide. -/

run_cmd do
  for declaration in #[`Feit.B3LinearOriginalShapeSourceR48.RawShape.corrected_square, `Feit.B3LinearOriginalShapeSourceR48.RawShape.signed_primitive, `Feit.B3LinearOriginalShapeSourceR48.RawShape.local_idempotent, `Feit.B3LinearOriginalShapeSourceR48.RawShape.local_irreducible, `Feit.B3LinearOriginalShapeSourceR48.RawShape.local_characters_distinct, `Feit.B3LinearOriginalSixGeneratorsR48.original_six_generators, `Feit.B3LinearOriginalSixFamilyR48.signedRange, `Feit.B3LinearOriginalSixFamilyR48.character, `Feit.B3LinearOriginalSixFamilyR48.character_sign_distinct, `Feit.B3LinearOriginalSixFamilyR48.signedRange_value, `Feit.B3LinearOriginalSixFamilyR48.original_six_characters_distinct, `Feit.B3LinearOriginalSixFamilyR48.original_six_character_count, `Feit.B3LinearOriginalSixCensusR48.original_constituent_equiv, `Feit.B3LinearOriginalSixCensusR48.original_signed_occurs, `Feit.B3LinearOriginalSixCensusR48.original_constituent_support, `Feit.B3LinearOriginalSixCensusR48.original_constituent_count, `Feit.B3LinearOriginalJordanSixR48.original_jordan_restriction_support, `Feit.B3LinearOriginalJordanSixR48.original_jordan_restriction_count, `Feit.B3LinearOriginalSixStabilizersR48.original_six_full_stabilizers] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"



feit_assert_module_axioms Feit.B3LinearOriginalShapeSourceR48
feit_assert_module_axioms Feit.B3LinearOriginalSixGeneratorsR48
feit_assert_module_axioms Feit.B3LinearOriginalSixFamilyR48
feit_assert_module_axioms Feit.B3LinearOriginalSixCensusR48
feit_assert_module_axioms Feit.B3LinearOriginalJordanSixR48
feit_assert_module_axioms Feit.B3LinearOriginalSixStabilizersR48

feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalShapeSourceR48.RawShape.corrected_square
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalShapeSourceR48.RawShape.signed_primitive
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalShapeSourceR48.RawShape.local_idempotent
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalShapeSourceR48.RawShape.local_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalShapeSourceR48.RawShape.local_characters_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixGeneratorsR48.original_six_generators
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixFamilyR48.character_sign_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixFamilyR48.signedRange_value
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixFamilyR48.original_six_characters_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixFamilyR48.original_six_character_count
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixCensusR48.original_constituent_equiv
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixCensusR48.original_signed_occurs
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixCensusR48.original_constituent_support
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixCensusR48.original_constituent_count
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalJordanSixR48.original_jordan_restriction_support
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalJordanSixR48.original_jordan_restriction_count
feit_assert_no_direct_conclusion_hypothesis Feit.B3LinearOriginalSixStabilizersR48.original_six_full_stabilizers

feit_report_type Feit.B3LinearOriginalShapeSourceR48.RawShape.local_characters_distinct
feit_report_type Feit.B3LinearOriginalSixGeneratorsR48.original_six_generators
feit_report_type Feit.B3LinearOriginalSixFamilyR48.original_six_character_count
feit_report_type Feit.B3LinearOriginalSixCensusR48.original_constituent_count
feit_report_type Feit.B3LinearOriginalJordanSixR48.original_jordan_restriction_count
feit_report_type Feit.B3LinearOriginalSixStabilizersR48.original_six_full_stabilizers

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3LinearOriginalShapeSourceR48, `Feit.B3LinearOriginalSixGeneratorsR48, `Feit.B3LinearOriginalSixFamilyR48, `Feit.B3LinearOriginalSixCensusR48, `Feit.B3LinearOriginalJordanSixR48, `Feit.B3LinearOriginalSixStabilizersR48] do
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
