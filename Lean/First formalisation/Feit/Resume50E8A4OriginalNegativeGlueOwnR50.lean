import Feit.AxiomGate
import Feit.E8A4OriginalNegativeGlueR50

/-! New-only audit of the exact second original glue orientation.
Canonical lattice, reflection-word and quotient proofs are reused, not replayed.
Algebraic normalizer/source identification remains separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8A4OriginalNegativeGlueR50.negateSecond,
      `Feit.E8A4OriginalNegativeGlueR50.negativeGlued,
      `Feit.E8A4OriginalNegativeGlueR50.mem_negativeGlued,
      `Feit.E8A4OriginalNegativeGlueR50.negativeEquiv,
      `Feit.E8A4OriginalNegativeGlueR50.negativeEquiv_value,
      `Feit.E8A4OriginalNegativeGlueR50.negateSecond_rootPair,
      `Feit.E8A4OriginalNegativeGlueR50.negativeRootPair,
      `Feit.E8A4OriginalNegativeGlueR50.negativeRootPair_map,
      `Feit.E8A4OriginalNegativeGlueR50.negativeQuarterTurn,
      `Feit.E8A4OriginalNegativeGlueR50.negativeQuarterTurn_value,
      `Feit.E8A4OriginalNegativeGlueR50.original_negative_turn_conjugation,
      `Feit.E8A4OriginalNegativeGlueR50.negativeQuarterTurn_twice,
      `Feit.E8A4OriginalNegativeGlueR50.NegativeQuotient,
      `Feit.E8A4OriginalNegativeGlueR50.negativeQuotientEquiv,
      `Feit.E8A4OriginalNegativeGlueR50.negativeQuotientEquiv_mk,
      `Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_card,
      `Feit.E8A4OriginalNegativeGlueR50.negativeQuotientTurn,
      `Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_turn_mk,
      `Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_order,
      `Feit.E8A4OriginalNegativeGlueR50.negativeCoordinate,
      `Feit.E8A4OriginalNegativeGlueR50.negativeCoordinate_mk,
      `Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_scalar] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.E8A4OriginalNegativeGlueR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.mem_negativeGlued
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.negativeEquiv_value
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.negateSecond_rootPair
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.negativeRootPair_map
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.negativeQuarterTurn_value
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.original_negative_turn_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.negativeQuarterTurn_twice
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.negativeQuotientEquiv_mk
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_card
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_turn_mk
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_order
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.negativeCoordinate_mk
feit_assert_no_direct_conclusion_hypothesis Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_scalar
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negateSecond
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeGlued
feit_report_type Feit.E8A4OriginalNegativeGlueR50.mem_negativeGlued
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeEquiv
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeEquiv_value
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negateSecond_rootPair
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeRootPair
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeRootPair_map
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeQuarterTurn
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeQuarterTurn_value
feit_report_type Feit.E8A4OriginalNegativeGlueR50.original_negative_turn_conjugation
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeQuarterTurn_twice
feit_report_type Feit.E8A4OriginalNegativeGlueR50.NegativeQuotient
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeQuotientEquiv
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeQuotientEquiv_mk
feit_report_type Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_card
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeQuotientTurn
feit_report_type Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_turn_mk
feit_report_type Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_order
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeCoordinate
feit_report_type Feit.E8A4OriginalNegativeGlueR50.negativeCoordinate_mk
feit_report_type Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_scalar
#print Feit.E8A4OriginalNegativeGlueR50.original_negative_turn_conjugation
#print Feit.E8A4OriginalNegativeGlueR50.original_negative_quotient_order

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8A4OriginalNegativeGlueR50] do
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
