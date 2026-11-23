import Feit.AxiomGate
import Feit.B3OriginalPrimeFieldLowerPairR50

/-! New-only literal SL3 lower-pair audit. Source applicability of the
original prime-field Levi remains independently reviewed. Limited direct
controls do not substitute for that review. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.B3OriginalPrimeFieldLowerPairR50.pairMatrix_det,
      `Feit.B3OriginalPrimeFieldLowerPairR50.pair_injective,
      `Feit.B3OriginalPrimeFieldLowerPairR50.diagonal_matrix,
      `Feit.B3OriginalPrimeFieldLowerPairR50.unipotent_matrix,
      `Feit.B3OriginalPrimeFieldLowerPairR50.diagonal_order_four,
      `Feit.B3OriginalPrimeFieldLowerPairR50.unipotent_order,
      `Feit.B3OriginalPrimeFieldLowerPairR50.factors_injective,
      `Feit.B3OriginalPrimeFieldLowerPairR50.originalFactors_injective,
      `Feit.B3OriginalPrimeFieldLowerPairR50.originalFactors_fixed] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3OriginalPrimeFieldLowerPairR50
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPrimeFieldLowerPairR50.pair_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPrimeFieldLowerPairR50.diagonal_order_four
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPrimeFieldLowerPairR50.unipotent_order
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPrimeFieldLowerPairR50.factors_injective
feit_report_type Feit.B3OriginalPrimeFieldLowerPairR50.diagonal_matrix
feit_report_type Feit.B3OriginalPrimeFieldLowerPairR50.diagonal_order_four
feit_report_type Feit.B3OriginalPrimeFieldLowerPairR50.unipotent_order
feit_report_type Feit.B3OriginalPrimeFieldLowerPairR50.originalFactors_injective
feit_report_type Feit.B3OriginalPrimeFieldLowerPairR50.originalFactors_fixed

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.B3OriginalPrimeFieldLowerPairR50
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
