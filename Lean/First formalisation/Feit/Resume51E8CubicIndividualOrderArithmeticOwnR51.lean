import Feit.AxiomGate
import Feit.E8CubicIndividualOrderArithmeticR51

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 24000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E8CubicIndividualOrderArithmeticR51.DegreeDivisor,
    `Feit.E8CubicIndividualOrderArithmeticR51.ReducedOrder,
    `Feit.E8CubicIndividualOrderArithmeticR51.OriginalOrder,
    `Feit.E8CubicIndividualOrderArithmeticR51.degree_bounds,
    `Feit.E8CubicIndividualOrderArithmeticR51.original_order_constraints,
    `Feit.E8CubicIndividualOrderArithmeticR51.nine_exact_three_part,
    `Feit.E8CubicIndividualOrderArithmeticR51.divides_prime_to_three_part] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicIndividualOrderArithmeticR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicIndividualOrderArithmeticR51.degree_bounds
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicIndividualOrderArithmeticR51.original_order_constraints
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicIndividualOrderArithmeticR51.nine_exact_three_part
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicIndividualOrderArithmeticR51.divides_prime_to_three_part
feit_report_type Feit.E8CubicIndividualOrderArithmeticR51.DegreeDivisor
feit_report_type Feit.E8CubicIndividualOrderArithmeticR51.ReducedOrder
feit_report_type Feit.E8CubicIndividualOrderArithmeticR51.OriginalOrder
feit_report_type Feit.E8CubicIndividualOrderArithmeticR51.degree_bounds
feit_report_type Feit.E8CubicIndividualOrderArithmeticR51.original_order_constraints
feit_report_type Feit.E8CubicIndividualOrderArithmeticR51.nine_exact_three_part
feit_report_type Feit.E8CubicIndividualOrderArithmeticR51.divides_prime_to_three_part

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8CubicIndividualOrderArithmeticR51
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing module data"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | _ => "definition"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
