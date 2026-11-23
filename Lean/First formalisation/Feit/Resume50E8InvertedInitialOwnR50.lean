import Feit.AxiomGate
import Feit.E8InvertedOriginalInitialReductionR50
import Feit.E8InvertedOriginalParabolicProperR50
import Feit.E8InvertedOriginalSplitParameterR50

/-! First new-only audit of original rational-conjugacy, six-type filtering
and same-parabolic properness. Eight stored values, three module gates/inventories,
six limited theorem controls, six qualified20k type reports and two finite
label-definition prints. Exact original source application remains separate;
no retained Lang, Bonnafe finite list or relative-reflection audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E8InvertedOriginalInitialReductionR50.original_rational_conjugacy,
      `Feit.E8InvertedOriginalInitialReductionR50.nodeOrder,
      `Feit.E8InvertedOriginalInitialReductionR50.AllA,
      `Feit.E8InvertedOriginalInitialReductionR50.original_six_types,
      `Feit.E8InvertedOriginalParabolicProperR50.original_parabolic_proper,
      `Feit.E8InvertedOriginalSplitParameterR50.original_parameter_inverted,
      `Feit.E8InvertedOriginalSplitParameterR50.original_parameter_fixed,
      `Feit.E8InvertedOriginalSplitParameterR50.original_split_standardization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.E8InvertedOriginalInitialReductionR50
feit_assert_module_axioms Feit.E8InvertedOriginalParabolicProperR50
feit_assert_module_axioms Feit.E8InvertedOriginalSplitParameterR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSplitParameterR50.original_parameter_inverted
feit_report_type Feit.E8InvertedOriginalSplitParameterR50.original_parameter_inverted
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSplitParameterR50.original_parameter_fixed
feit_report_type Feit.E8InvertedOriginalSplitParameterR50.original_parameter_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSplitParameterR50.original_split_standardization
feit_report_type Feit.E8InvertedOriginalSplitParameterR50.original_split_standardization
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalInitialReductionR50.original_rational_conjugacy
feit_report_type Feit.E8InvertedOriginalInitialReductionR50.original_rational_conjugacy
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalInitialReductionR50.original_six_types
feit_report_type Feit.E8InvertedOriginalInitialReductionR50.original_six_types
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalParabolicProperR50.original_parabolic_proper
feit_report_type Feit.E8InvertedOriginalParabolicProperR50.original_parabolic_proper

#print Feit.E8InvertedOriginalInitialReductionR50.nodeOrder
#print Feit.E8InvertedOriginalInitialReductionR50.AllA

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8InvertedOriginalInitialReductionR50, `Feit.E8InvertedOriginalParabolicProperR50, `Feit.E8InvertedOriginalSplitParameterR50] do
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
