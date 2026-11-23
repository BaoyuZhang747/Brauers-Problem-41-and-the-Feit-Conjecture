import Feit.AxiomGate
import Feit.E6TwistedAntiOriginalRangeR54

/-! First new-only audit of the actual ANTI9--10 corrected primitive-range construction.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6TwistedAntiOriginalRangeR54.a3Map,
      `Feit.E6TwistedAntiOriginalRangeR54.a3Map_surjective,
      `Feit.E6TwistedAntiOriginalRangeR54.supported_opposition,
      `Feit.E6TwistedAntiOriginalRangeR54.normalizedLongest,
      `Feit.E6TwistedAntiOriginalRangeR54.normalized_inner_of_generators,
      `Feit.E6TwistedAntiOriginalRangeR54.projected_supported_opposition,
      `Feit.E6TwistedAntiOriginalRangeR54.circuitUnit,
      `Feit.E6TwistedAntiOriginalRangeR54.circuit_period,
      `Feit.E6TwistedAntiOriginalRangeR54.actual_inner,
      `Feit.E6TwistedAntiOriginalRangeR54.corrected_full_commutes,
      `Feit.E6TwistedAntiOriginalRangeR54.corrected_period,
      `Feit.E6TwistedAntiOriginalRangeR54.corrected_covariance,
      `Feit.E6TwistedAntiOriginalRangeR54.extension,
      `Feit.E6TwistedAntiOriginalRangeR54.extension_inl,
      `Feit.E6TwistedAntiOriginalRangeR54.extension_generator_apply,
      `Feit.E6TwistedAntiOriginalRangeR54.primitive_extension_irreducible] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedAntiOriginalRangeR54
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.a3Map
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.a3Map
#print Feit.E6TwistedAntiOriginalRangeR54.a3Map
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.a3Map_surjective
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.a3Map_surjective
#print Feit.E6TwistedAntiOriginalRangeR54.a3Map_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.supported_opposition
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.supported_opposition
#print Feit.E6TwistedAntiOriginalRangeR54.supported_opposition
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.normalizedLongest
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.normalizedLongest
#print Feit.E6TwistedAntiOriginalRangeR54.normalizedLongest
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.normalized_inner_of_generators
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.normalized_inner_of_generators
#print Feit.E6TwistedAntiOriginalRangeR54.normalized_inner_of_generators
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.projected_supported_opposition
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.projected_supported_opposition
#print Feit.E6TwistedAntiOriginalRangeR54.projected_supported_opposition
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.circuitUnit
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.circuitUnit
#print Feit.E6TwistedAntiOriginalRangeR54.circuitUnit
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.circuit_period
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.circuit_period
#print Feit.E6TwistedAntiOriginalRangeR54.circuit_period
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.actual_inner
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.actual_inner
#print Feit.E6TwistedAntiOriginalRangeR54.actual_inner
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.corrected_full_commutes
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.corrected_full_commutes
#print Feit.E6TwistedAntiOriginalRangeR54.corrected_full_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.corrected_period
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.corrected_period
#print Feit.E6TwistedAntiOriginalRangeR54.corrected_period
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.corrected_covariance
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.corrected_covariance
#print Feit.E6TwistedAntiOriginalRangeR54.corrected_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.extension
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.extension
#print Feit.E6TwistedAntiOriginalRangeR54.extension
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.extension_inl
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.extension_inl
#print Feit.E6TwistedAntiOriginalRangeR54.extension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.extension_generator_apply
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.extension_generator_apply
#print Feit.E6TwistedAntiOriginalRangeR54.extension_generator_apply
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalRangeR54.primitive_extension_irreducible
feit_report_type Feit.E6TwistedAntiOriginalRangeR54.primitive_extension_irreducible
#print Feit.E6TwistedAntiOriginalRangeR54.primitive_extension_irreducible

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedAntiOriginalRangeR54] do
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

