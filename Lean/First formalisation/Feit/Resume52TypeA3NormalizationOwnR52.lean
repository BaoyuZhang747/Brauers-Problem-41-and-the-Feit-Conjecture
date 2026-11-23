import Feit.AxiomGate
import Feit.TypeA3FullTwistNormalizationR52

/-! First new-only audit of the same-component A3 normalization caller. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TypeA3FullTwistNormalizationR52.same_partitionExponent,
      `Feit.TypeA3FullTwistNormalizationR52.halfExponent,
      `Feit.TypeA3FullTwistNormalizationR52.halfExponent_double,
      `Feit.TypeA3FullTwistNormalizationR52.halfExponent_nonnegative,
      `Feit.TypeA3FullTwistNormalizationR52.normalizingScalar,
      `Feit.TypeA3FullTwistNormalizationR52.normalizingScalar_ne_zero,
      `Feit.TypeA3FullTwistNormalizationR52.normalizingScalar_square,
      `Feit.TypeA3FullTwistNormalizationR52.same_component_normalized_involution] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TypeA3FullTwistNormalizationR52
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistNormalizationR52.same_partitionExponent
feit_report_type Feit.TypeA3FullTwistNormalizationR52.same_partitionExponent
feit_report_type Feit.TypeA3FullTwistNormalizationR52.halfExponent
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistNormalizationR52.halfExponent_double
feit_report_type Feit.TypeA3FullTwistNormalizationR52.halfExponent_double
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistNormalizationR52.halfExponent_nonnegative
feit_report_type Feit.TypeA3FullTwistNormalizationR52.halfExponent_nonnegative
feit_report_type Feit.TypeA3FullTwistNormalizationR52.normalizingScalar
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistNormalizationR52.normalizingScalar_ne_zero
feit_report_type Feit.TypeA3FullTwistNormalizationR52.normalizingScalar_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistNormalizationR52.normalizingScalar_square
feit_report_type Feit.TypeA3FullTwistNormalizationR52.normalizingScalar_square
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistNormalizationR52.same_component_normalized_involution
feit_report_type Feit.TypeA3FullTwistNormalizationR52.same_component_normalized_involution
#print Feit.TypeA3FullTwistNormalizationR52.same_partitionExponent
#print Feit.TypeA3FullTwistNormalizationR52.halfExponent
#print Feit.TypeA3FullTwistNormalizationR52.halfExponent_double
#print Feit.TypeA3FullTwistNormalizationR52.halfExponent_nonnegative
#print Feit.TypeA3FullTwistNormalizationR52.normalizingScalar
#print Feit.TypeA3FullTwistNormalizationR52.normalizingScalar_ne_zero
#print Feit.TypeA3FullTwistNormalizationR52.normalizingScalar_square
#print Feit.TypeA3FullTwistNormalizationR52.same_component_normalized_involution

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TypeA3FullTwistNormalizationR52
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
