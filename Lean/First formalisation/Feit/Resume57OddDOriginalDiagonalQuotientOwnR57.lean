import Feit.AxiomGate
import Feit.OddDOriginalDiagonalQuotientR57

/-! First new-only audit of the original antidiagonal fixed-point obstruction and derived quotient data.
Exact passed mathematical parent is mandatory before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalDiagonalQuotientR57.antidiagonal,
      `Feit.OddDOriginalDiagonalQuotientR57.diagonalKernel,
      `Feit.OddDOriginalDiagonalQuotientR57.centre_card_four,
      `Feit.OddDOriginalDiagonalQuotientR57.diagonal_fixed,
      `Feit.OddDOriginalDiagonalQuotientR57.spinImage,
      `Feit.OddDOriginalDiagonalQuotientR57.torusImage,
      `Feit.OddDOriginalDiagonalQuotientR57.boundary,
      `Feit.OddDOriginalDiagonalQuotientR57.original_diagonal_data] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalDiagonalQuotientR57
feit_report_type Feit.OddDOriginalDiagonalQuotientR57.antidiagonal
#print Feit.OddDOriginalDiagonalQuotientR57.antidiagonal
feit_report_type Feit.OddDOriginalDiagonalQuotientR57.diagonalKernel
#print Feit.OddDOriginalDiagonalQuotientR57.diagonalKernel
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalDiagonalQuotientR57.centre_card_four
feit_report_type Feit.OddDOriginalDiagonalQuotientR57.centre_card_four
#print Feit.OddDOriginalDiagonalQuotientR57.centre_card_four
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalDiagonalQuotientR57.diagonal_fixed
feit_report_type Feit.OddDOriginalDiagonalQuotientR57.diagonal_fixed
#print Feit.OddDOriginalDiagonalQuotientR57.diagonal_fixed
feit_report_type Feit.OddDOriginalDiagonalQuotientR57.spinImage
#print Feit.OddDOriginalDiagonalQuotientR57.spinImage
feit_report_type Feit.OddDOriginalDiagonalQuotientR57.torusImage
#print Feit.OddDOriginalDiagonalQuotientR57.torusImage
feit_report_type Feit.OddDOriginalDiagonalQuotientR57.boundary
#print Feit.OddDOriginalDiagonalQuotientR57.boundary
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalDiagonalQuotientR57.original_diagonal_data
feit_report_type Feit.OddDOriginalDiagonalQuotientR57.original_diagonal_data
#print Feit.OddDOriginalDiagonalQuotientR57.original_diagonal_data

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalDiagonalQuotientR57] do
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
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

