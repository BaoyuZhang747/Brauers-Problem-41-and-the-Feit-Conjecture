import Feit.AxiomGate
import Feit.CyclicCocycleArbitraryGroupR54

/-! First new-only stored-expression and focused semantic audit of the arbitrary
finite acting group adapter: ten declarations, eight theorem controls. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.CyclicCocycleArbitraryGroupR54.equal_of_action_equal,
      `Feit.CyclicCocycleArbitraryGroupR54.imageCocycle,
      `Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_apply,
      `Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_isCocycle,
      `Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_pointwise,
      `Feit.CyclicCocycleArbitraryGroupR54.reduceAction,
      `Feit.CyclicCocycleArbitraryGroupR54.reduced_image_range,
      `Feit.CyclicCocycleArbitraryGroupR54.twice_is_coboundary,
      `Feit.CyclicCocycleArbitraryGroupR54.is_coboundary_of_two_primary_cyclic,
      `Feit.CyclicCocycleArbitraryGroupR54.is_coboundary_of_subgroup] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.CyclicCocycleArbitraryGroupR54
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicCocycleArbitraryGroupR54.equal_of_action_equal
feit_report_type Feit.CyclicCocycleArbitraryGroupR54.equal_of_action_equal
#print Feit.CyclicCocycleArbitraryGroupR54.equal_of_action_equal
feit_report_type Feit.CyclicCocycleArbitraryGroupR54.imageCocycle
#print Feit.CyclicCocycleArbitraryGroupR54.imageCocycle
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_apply
feit_report_type Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_apply
#print Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_apply
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_isCocycle
feit_report_type Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_isCocycle
#print Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_isCocycle
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_pointwise
feit_report_type Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_pointwise
#print Feit.CyclicCocycleArbitraryGroupR54.imageCocycle_pointwise
feit_report_type Feit.CyclicCocycleArbitraryGroupR54.reduceAction
#print Feit.CyclicCocycleArbitraryGroupR54.reduceAction
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicCocycleArbitraryGroupR54.reduced_image_range
feit_report_type Feit.CyclicCocycleArbitraryGroupR54.reduced_image_range
#print Feit.CyclicCocycleArbitraryGroupR54.reduced_image_range
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicCocycleArbitraryGroupR54.twice_is_coboundary
feit_report_type Feit.CyclicCocycleArbitraryGroupR54.twice_is_coboundary
#print Feit.CyclicCocycleArbitraryGroupR54.twice_is_coboundary
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicCocycleArbitraryGroupR54.is_coboundary_of_two_primary_cyclic
feit_report_type Feit.CyclicCocycleArbitraryGroupR54.is_coboundary_of_two_primary_cyclic
#print Feit.CyclicCocycleArbitraryGroupR54.is_coboundary_of_two_primary_cyclic
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicCocycleArbitraryGroupR54.is_coboundary_of_subgroup
feit_report_type Feit.CyclicCocycleArbitraryGroupR54.is_coboundary_of_subgroup
#print Feit.CyclicCocycleArbitraryGroupR54.is_coboundary_of_subgroup

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.CyclicCocycleArbitraryGroupR54] do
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
