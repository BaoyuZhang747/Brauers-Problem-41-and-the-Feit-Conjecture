import Feit.AxiomGate
import Feit.E8CubicOriginalThirtyFactorR51

/-! First new-only audit of the original rank-eight order-thirty characteristic and minimal polynomial deductions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E8CubicOriginalThirtyFactorR51.original_factor_order_relation,
      `Feit.E8CubicOriginalThirtyFactorR51.original_rank_eight_index,
      `Feit.E8CubicOriginalThirtyFactorR51.original_integer_weyl_polynomial,
      `Feit.E8CubicOriginalThirtyFactorR51.original_minpoly_from_integer_weyl_polynomial] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalThirtyFactorR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalThirtyFactorR51.original_factor_order_relation
feit_report_type Feit.E8CubicOriginalThirtyFactorR51.original_factor_order_relation
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalThirtyFactorR51.original_rank_eight_index
feit_report_type Feit.E8CubicOriginalThirtyFactorR51.original_rank_eight_index
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalThirtyFactorR51.original_integer_weyl_polynomial
feit_report_type Feit.E8CubicOriginalThirtyFactorR51.original_integer_weyl_polynomial
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalThirtyFactorR51.original_minpoly_from_integer_weyl_polynomial
feit_report_type Feit.E8CubicOriginalThirtyFactorR51.original_minpoly_from_integer_weyl_polynomial
#print Feit.E8CubicOriginalThirtyFactorR51.original_integer_weyl_polynomial

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicOriginalThirtyFactorR51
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
