import Feit.AxiomGate
import Feit.EvenDTrialityOriginalLeviClassesR51
import Feit.EvenDTrialityOriginalOuterDispatchR51
import Feit.EvenDTrialityOriginalA2ClassR51

/-! First new-only D4 root-class, actual outer-subgroup and A2 coordinate audit.
All exact final mathematical parents must pass before installation. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 16000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDTrialityOriginalLeviClassesR51.outerNode,
      `Feit.EvenDTrialityOriginalLeviClassesR51.simple,
      `Feit.EvenDTrialityOriginalLeviClassesR51.outerRoot,
      `Feit.EvenDTrialityOriginalLeviClassesR51.a1SquaredSimple,
      `Feit.EvenDTrialityOriginalLeviClassesR51.a3Simple,
      `Feit.EvenDTrialityOriginalLeviClassesR51.proper_simple_subset,
      `Feit.EvenDTrialityOriginalLeviClassesR51.a1SquaredRoots,
      `Feit.EvenDTrialityOriginalLeviClassesR51.a1_squared_classes_distinct,
      `Feit.EvenDTrialityOriginalLeviClassesR51.a3Normal,
      `Feit.EvenDTrialityOriginalLeviClassesR51.a3_normal_pairings,
      `Feit.EvenDTrialityOriginalLeviClassesR51.a3_normal_norm,
      `Feit.EvenDTrialityOriginalLeviClassesR51.a3_classes_distinct,
      `Feit.EvenDTrialityOriginalLeviClassesR51.trialityLabel,
      `Feit.EvenDTrialityOriginalLeviClassesR51.involutionLabel,
      `Feit.EvenDTrialityOriginalLeviClassesR51.involutionMatrix,
      `Feit.EvenDTrialityOriginalLeviClassesR51.a1_squared_graph_actions,
      `Feit.EvenDTrialityOriginalLeviClassesR51.a3_graph_actions,
      `Feit.EvenDTrialityOriginalLeviClassesR51.triality_has_no_fixed_class,
      `Feit.EvenDTrialityOriginalOuterDispatchR51.Graph,
      `Feit.EvenDTrialityOriginalOuterDispatchR51.triality,
      `Feit.EvenDTrialityOriginalOuterDispatchR51.triality_on_labels,
      `Feit.EvenDTrialityOriginalOuterDispatchR51.graph_cases,
      `Feit.EvenDTrialityOriginalOuterDispatchR51.nonidentity_graph_cases,
      `Feit.EvenDTrialityOriginalOuterDispatchR51.point_stabilizer_card,
      `Feit.EvenDTrialityOriginalOuterDispatchR51.graph_subgroup_fixing_class,
      `Feit.EvenDTrialityOriginalOuterDispatchR51.original_pure_triality,
      `Feit.EvenDTrialityOriginalOuterDispatchR51.original_pure_C3,
      `Feit.EvenDTrialityOriginalA2ClassR51.Exponents,
      `Feit.EvenDTrialityOriginalA2ClassR51.roots,
      `Feit.EvenDTrialityOriginalA2ClassR51.rootValue,
      `Feit.EvenDTrialityOriginalA2ClassR51.zeroRoots,
      `Feit.EvenDTrialityOriginalA2ClassR51.zeros,
      `Feit.EvenDTrialityOriginalA2ClassR51.A2_zero_pattern,
      `Feit.EvenDTrialityOriginalA2ClassR51.normal,
      `Feit.EvenDTrialityOriginalA2ClassR51.chosenPermutation,
      `Feit.EvenDTrialityOriginalA2ClassR51.baseSigns,
      `Feit.EvenDTrialityOriginalA2ClassR51.chosenSigns,
      `Feit.EvenDTrialityOriginalA2ClassR51.signedAction,
      `Feit.EvenDTrialityOriginalA2ClassR51.chosen_normalization,
      `Feit.EvenDTrialityOriginalA2ClassR51.original_A2_exponent_normalization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDTrialityOriginalLeviClassesR51
feit_assert_module_axioms Feit.EvenDTrialityOriginalOuterDispatchR51
feit_assert_module_axioms Feit.EvenDTrialityOriginalA2ClassR51
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalLeviClassesR51.proper_simple_subset
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalLeviClassesR51.a1_squared_classes_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalLeviClassesR51.a3_normal_pairings
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalLeviClassesR51.a3_normal_norm
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalLeviClassesR51.a3_classes_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalLeviClassesR51.a1_squared_graph_actions
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalLeviClassesR51.a3_graph_actions
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalLeviClassesR51.triality_has_no_fixed_class
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalOuterDispatchR51.triality_on_labels
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalOuterDispatchR51.graph_cases
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalOuterDispatchR51.nonidentity_graph_cases
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalOuterDispatchR51.point_stabilizer_card
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalOuterDispatchR51.graph_subgroup_fixing_class
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalOuterDispatchR51.original_pure_triality
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalOuterDispatchR51.original_pure_C3
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalA2ClassR51.A2_zero_pattern
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalA2ClassR51.chosen_normalization
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityOriginalA2ClassR51.original_A2_exponent_normalization
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.outerNode
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.simple
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.outerRoot
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.a1SquaredSimple
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.a3Simple
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.proper_simple_subset
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.a1SquaredRoots
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.a1_squared_classes_distinct
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.a3Normal
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.a3_normal_pairings
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.a3_normal_norm
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.a3_classes_distinct
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.trialityLabel
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.involutionLabel
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.involutionMatrix
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.a1_squared_graph_actions
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.a3_graph_actions
feit_report_type Feit.EvenDTrialityOriginalLeviClassesR51.triality_has_no_fixed_class
feit_report_type Feit.EvenDTrialityOriginalOuterDispatchR51.Graph
feit_report_type Feit.EvenDTrialityOriginalOuterDispatchR51.triality
feit_report_type Feit.EvenDTrialityOriginalOuterDispatchR51.triality_on_labels
feit_report_type Feit.EvenDTrialityOriginalOuterDispatchR51.graph_cases
feit_report_type Feit.EvenDTrialityOriginalOuterDispatchR51.nonidentity_graph_cases
feit_report_type Feit.EvenDTrialityOriginalOuterDispatchR51.point_stabilizer_card
feit_report_type Feit.EvenDTrialityOriginalOuterDispatchR51.graph_subgroup_fixing_class
feit_report_type Feit.EvenDTrialityOriginalOuterDispatchR51.original_pure_triality
feit_report_type Feit.EvenDTrialityOriginalOuterDispatchR51.original_pure_C3
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.Exponents
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.roots
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.rootValue
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.zeroRoots
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.zeros
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.A2_zero_pattern
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.normal
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.chosenPermutation
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.baseSigns
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.chosenSigns
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.signedAction
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.chosen_normalization
feit_report_type Feit.EvenDTrialityOriginalA2ClassR51.original_A2_exponent_normalization

run_cmd do
  let environment ← getEnv
  for moduleName in #[
      `Feit.EvenDTrialityOriginalLeviClassesR51,
      `Feit.EvenDTrialityOriginalOuterDispatchR51,
      `Feit.EvenDTrialityOriginalA2ClassR51] do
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
