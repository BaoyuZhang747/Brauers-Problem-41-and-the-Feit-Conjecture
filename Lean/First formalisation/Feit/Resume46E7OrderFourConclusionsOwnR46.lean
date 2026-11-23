import Feit.AxiomGate
import Feit.E7OrderFourOriginalStabilizersR46
import Feit.E7OrderFourOriginalFaithfulnessR46
import Feit.E7OriginalParentFullStabilizerR46
import Feit.E7OrderFourOriginalSingleStabilizersR46
import Feit.E7OrderFourOriginalConclusionR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Five new original order-four concluding modules only. Eight selected
serialized checks and limited direct-premise controls, two qualified type
reports, five inventories. The earlier eight-module audit is not replayed.
Actual source applicability is separate: the exact quotient, uniform
pairings and Jordan family, diagonal-field factorization and quasisimple
proper-normal-subgroup property remain explicit hypotheses. -/

run_cmd do
  for declaration in #[`Feit.E7OrderFourOriginalStabilizersR46.fixed_stabilizer,
      `Feit.E7OrderFourOriginalStabilizersR46.original_split_paired_stabilizers,
      `Feit.E7OrderFourOriginalStabilizersR46.original_twisted_stabilizers,
      `Feit.E7OrderFourOriginalFaithfulnessR46.original_split_trivial_center,
      `Feit.E7OrderFourOriginalFaithfulnessR46.original_twisted_faithful,
      `Feit.E7OriginalParentFullStabilizerR46.original_parent_full_stabilizer,
      `Feit.E7OrderFourOriginalSingleStabilizersR46.original_single_stabilizers,
      `Feit.E7OrderFourOriginalConclusionR46.original_order_four_conclusions] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderFourOriginalStabilizersR46
feit_assert_module_axioms Feit.E7OrderFourOriginalFaithfulnessR46
feit_assert_module_axioms Feit.E7OriginalParentFullStabilizerR46
feit_assert_module_axioms Feit.E7OrderFourOriginalSingleStabilizersR46
feit_assert_module_axioms Feit.E7OrderFourOriginalConclusionR46

feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalStabilizersR46.fixed_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalStabilizersR46.original_split_paired_stabilizers
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalStabilizersR46.original_twisted_stabilizers
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalFaithfulnessR46.original_split_trivial_center
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalFaithfulnessR46.original_twisted_faithful
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalParentFullStabilizerR46.original_parent_full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalSingleStabilizersR46.original_single_stabilizers
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalConclusionR46.original_order_four_conclusions

feit_report_type Feit.E7OrderFourOriginalFaithfulnessR46.original_twisted_faithful
feit_report_type Feit.E7OrderFourOriginalConclusionR46.original_order_four_conclusions

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderFourOriginalStabilizersR46,
      `Feit.E7OrderFourOriginalFaithfulnessR46,
      `Feit.E7OriginalParentFullStabilizerR46,
      `Feit.E7OrderFourOriginalSingleStabilizersR46,
      `Feit.E7OrderFourOriginalConclusionR46] do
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
