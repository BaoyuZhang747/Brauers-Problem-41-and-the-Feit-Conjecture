import Feit.AxiomGate
import Feit.RationalNormScalarR53

/-! First new-only stored-expression and focused semantic audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.RationalNormScalarR53.positive_power_one,
      `Feit.RationalNormScalarR53.scalar_period_iff,
      `Feit.RationalNormScalarR53.rational_square_iff_normalizer,
      `Feit.RationalNormScalarR53.exists_scalar_period_iff] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.RationalNormScalarR53
feit_assert_no_direct_conclusion_hypothesis Feit.RationalNormScalarR53.positive_power_one
feit_report_type Feit.RationalNormScalarR53.positive_power_one
#print Feit.RationalNormScalarR53.positive_power_one
feit_assert_no_direct_conclusion_hypothesis Feit.RationalNormScalarR53.scalar_period_iff
feit_report_type Feit.RationalNormScalarR53.scalar_period_iff
#print Feit.RationalNormScalarR53.scalar_period_iff
feit_assert_no_direct_conclusion_hypothesis Feit.RationalNormScalarR53.rational_square_iff_normalizer
feit_report_type Feit.RationalNormScalarR53.rational_square_iff_normalizer
#print Feit.RationalNormScalarR53.rational_square_iff_normalizer
feit_assert_no_direct_conclusion_hypothesis Feit.RationalNormScalarR53.exists_scalar_period_iff
feit_report_type Feit.RationalNormScalarR53.exists_scalar_period_iff
#print Feit.RationalNormScalarR53.exists_scalar_period_iff

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.RationalNormScalarR53] do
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
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains placeholder: {declaration}"
