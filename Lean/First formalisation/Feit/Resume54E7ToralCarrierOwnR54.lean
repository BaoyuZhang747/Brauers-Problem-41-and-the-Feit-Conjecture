import Feit.AxiomGate
import Feit.E7ToralTwoPrimeCarrierMatchedR54
import Feit.E7ToralRawCarrierFromLangR54

/-! First new-only audit of the raw two-prime toral carrier and its
same-upper matched assembly. Older imported proofs are not re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7ToralRawCarrierR54.RawCarrier.period,
      `Feit.E7ToralRawCarrierR54.RawCarrier.power_mem,
      `Feit.E7ToralRawCarrierR54.RawCarrier.value_power,
      `Feit.E7ToralRawCarrierR54.RawCarrier.line,
      `Feit.E7ToralRawCarrierR54.RawCarrier.line_subgroup,
      `Feit.E7ToralRawCarrierR54.RawCarrier.intersection,
      `Feit.E7ToralRawCarrierR54.RawCarrier.cover,
      `Feit.E7ToralRawCarrierR54.RawCarrier.geometry,
      `Feit.E7ToralRawCarrierR54.RawCarrier.normalEquiv,
      `Feit.E7ToralRawCarrierR54.RawCarrier.lowerLine,
      `Feit.E7ToralRawCarrierR54.RawCarrier.alpha,
      `Feit.E7ToralRawCarrierR54.RawCarrier.alpha_field,
      `Feit.E7ToralRawCarrierR54.RawCarrier.line_normal,
      `Feit.E7ToralRawCarrierR54.RawCarrier.lower_affords,
      `Feit.E7ToralRawCarrierR54.RawCarrier.scalarCharacter,
      `Feit.E7ToralRawCarrierR54.RawCarrier.lower_scalar,
      `Feit.E7ToralTwoPrimeCarrierMatchedR54.exists_matched_pair,
      `Feit.E7ToralRawCarrierFromLangR54.rawFamily] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7ToralRawCarrierR54
feit_assert_module_axioms Feit.E7ToralTwoPrimeCarrierMatchedR54
feit_assert_module_axioms Feit.E7ToralRawCarrierFromLangR54
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.period
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.power_mem
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.value_power
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.line_subgroup
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.intersection
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.cover
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.geometry
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.alpha_field
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.line_normal
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.lower_affords
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralRawCarrierR54.RawCarrier.lower_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralTwoPrimeCarrierMatchedR54.exists_matched_pair

#print Feit.E7ToralRawCarrierR54.RawCarrier
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.period
#print Feit.E7ToralRawCarrierR54.RawCarrier.period
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.power_mem
#print Feit.E7ToralRawCarrierR54.RawCarrier.power_mem
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.value_power
#print Feit.E7ToralRawCarrierR54.RawCarrier.value_power
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.line
#print Feit.E7ToralRawCarrierR54.RawCarrier.line
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.line_subgroup
#print Feit.E7ToralRawCarrierR54.RawCarrier.line_subgroup
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.intersection
#print Feit.E7ToralRawCarrierR54.RawCarrier.intersection
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.cover
#print Feit.E7ToralRawCarrierR54.RawCarrier.cover
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.geometry
#print Feit.E7ToralRawCarrierR54.RawCarrier.geometry
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.normalEquiv
#print Feit.E7ToralRawCarrierR54.RawCarrier.normalEquiv
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.lowerLine
#print Feit.E7ToralRawCarrierR54.RawCarrier.lowerLine
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.alpha
#print Feit.E7ToralRawCarrierR54.RawCarrier.alpha
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.alpha_field
#print Feit.E7ToralRawCarrierR54.RawCarrier.alpha_field
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.line_normal
#print Feit.E7ToralRawCarrierR54.RawCarrier.line_normal
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.lower_affords
#print Feit.E7ToralRawCarrierR54.RawCarrier.lower_affords
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.scalarCharacter
#print Feit.E7ToralRawCarrierR54.RawCarrier.scalarCharacter
feit_report_type Feit.E7ToralRawCarrierR54.RawCarrier.lower_scalar
#print Feit.E7ToralRawCarrierR54.RawCarrier.lower_scalar
feit_report_type Feit.E7ToralTwoPrimeCarrierMatchedR54.exists_matched_pair
#print Feit.E7ToralTwoPrimeCarrierMatchedR54.exists_matched_pair
feit_report_type Feit.E7ToralRawCarrierFromLangR54.rawFamily
#print Feit.E7ToralRawCarrierFromLangR54.rawFamily

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7ToralRawCarrierR54, `Feit.E7ToralTwoPrimeCarrierMatchedR54, `Feit.E7ToralRawCarrierFromLangR54] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains a placeholder: {declaration}"
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
