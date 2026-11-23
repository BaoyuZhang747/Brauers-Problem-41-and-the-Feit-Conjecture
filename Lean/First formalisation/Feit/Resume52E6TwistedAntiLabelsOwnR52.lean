import Feit.AxiomGate
import Feit.E6TwistedAntiLabelsR52

/-! First new-only audit of the original twisted E6 anti-label arithmetic. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E6TwistedAntiLabelsR52.B4Labels,
      `Feit.E6TwistedAntiLabelsR52.b4_labels_card,
      `Feit.E6TwistedAntiLabelsR52.SplitLabels,
      `Feit.E6TwistedAntiLabelsR52.TwistedLabels,
      `Feit.E6TwistedAntiLabelsR52.split_labels_card,
      `Feit.E6TwistedAntiLabelsR52.twisted_labels_card,
      `Feit.E6TwistedAntiLabelsR52.listedRows,
      `Feit.E6TwistedAntiLabelsR52.listedShape,
      `Feit.E6TwistedAntiLabelsR52.listedShape_injective,
      `Feit.E6TwistedAntiLabelsR52.listedShape_bijective,
      `Feit.E6TwistedAntiLabelsR52.shapeEquiv,
      `Feit.E6TwistedAntiLabelsR52.diagramEquiv,
      `Feit.E6TwistedAntiLabelsR52.shapeExponent,
      `Feit.E6TwistedAntiLabelsR52.partitionExponent,
      `Feit.E6TwistedAntiLabelsR52.partitionExponent_diagram,
      `Feit.E6TwistedAntiLabelsR52.exponentTable,
      `Feit.E6TwistedAntiLabelsR52.listed_exponents,
      `Feit.E6TwistedAntiLabelsR52.diagram_exponents,
      `Feit.E6TwistedAntiLabelsR52.exponent_even,
      `Feit.E6TwistedAntiLabelsR52.exponent_nonnegative,
      `Feit.E6TwistedAntiLabelsR52.swapLabel,
      `Feit.E6TwistedAntiLabelsR52.swapLabel_involutive,
      `Feit.E6TwistedAntiLabelsR52.swapLabel_fixed_iff,
      `Feit.E6TwistedAntiLabelsR52.twistedLabelEquiv,
      `Feit.E6TwistedAntiLabelsR52.equal_label_card,
      `Feit.E6TwistedAntiLabelsR52.unequal_label_card,
      `Feit.E6TwistedAntiLabelsR52.unequal_label_not_fixed] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedAntiLabelsR52
feit_report_type Feit.E6TwistedAntiLabelsR52.B4Labels
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.b4_labels_card
feit_report_type Feit.E6TwistedAntiLabelsR52.b4_labels_card
feit_report_type Feit.E6TwistedAntiLabelsR52.SplitLabels
feit_report_type Feit.E6TwistedAntiLabelsR52.TwistedLabels
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.split_labels_card
feit_report_type Feit.E6TwistedAntiLabelsR52.split_labels_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.twisted_labels_card
feit_report_type Feit.E6TwistedAntiLabelsR52.twisted_labels_card
feit_report_type Feit.E6TwistedAntiLabelsR52.listedRows
feit_report_type Feit.E6TwistedAntiLabelsR52.listedShape
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.listedShape_injective
feit_report_type Feit.E6TwistedAntiLabelsR52.listedShape_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.listedShape_bijective
feit_report_type Feit.E6TwistedAntiLabelsR52.listedShape_bijective
feit_report_type Feit.E6TwistedAntiLabelsR52.shapeEquiv
feit_report_type Feit.E6TwistedAntiLabelsR52.diagramEquiv
feit_report_type Feit.E6TwistedAntiLabelsR52.shapeExponent
feit_report_type Feit.E6TwistedAntiLabelsR52.partitionExponent
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.partitionExponent_diagram
feit_report_type Feit.E6TwistedAntiLabelsR52.partitionExponent_diagram
feit_report_type Feit.E6TwistedAntiLabelsR52.exponentTable
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.listed_exponents
feit_report_type Feit.E6TwistedAntiLabelsR52.listed_exponents
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.diagram_exponents
feit_report_type Feit.E6TwistedAntiLabelsR52.diagram_exponents
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.exponent_even
feit_report_type Feit.E6TwistedAntiLabelsR52.exponent_even
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.exponent_nonnegative
feit_report_type Feit.E6TwistedAntiLabelsR52.exponent_nonnegative
feit_report_type Feit.E6TwistedAntiLabelsR52.swapLabel
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.swapLabel_involutive
feit_report_type Feit.E6TwistedAntiLabelsR52.swapLabel_involutive
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.swapLabel_fixed_iff
feit_report_type Feit.E6TwistedAntiLabelsR52.swapLabel_fixed_iff
feit_report_type Feit.E6TwistedAntiLabelsR52.twistedLabelEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.equal_label_card
feit_report_type Feit.E6TwistedAntiLabelsR52.equal_label_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.unequal_label_card
feit_report_type Feit.E6TwistedAntiLabelsR52.unequal_label_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiLabelsR52.unequal_label_not_fixed
feit_report_type Feit.E6TwistedAntiLabelsR52.unequal_label_not_fixed
#print Feit.E6TwistedAntiLabelsR52.B4Labels
#print Feit.E6TwistedAntiLabelsR52.b4_labels_card
#print Feit.E6TwistedAntiLabelsR52.SplitLabels
#print Feit.E6TwistedAntiLabelsR52.TwistedLabels
#print Feit.E6TwistedAntiLabelsR52.split_labels_card
#print Feit.E6TwistedAntiLabelsR52.twisted_labels_card
#print Feit.E6TwistedAntiLabelsR52.listedRows
#print Feit.E6TwistedAntiLabelsR52.listedShape
#print Feit.E6TwistedAntiLabelsR52.listedShape_injective
#print Feit.E6TwistedAntiLabelsR52.listedShape_bijective
#print Feit.E6TwistedAntiLabelsR52.shapeEquiv
#print Feit.E6TwistedAntiLabelsR52.diagramEquiv
#print Feit.E6TwistedAntiLabelsR52.shapeExponent
#print Feit.E6TwistedAntiLabelsR52.partitionExponent
#print Feit.E6TwistedAntiLabelsR52.partitionExponent_diagram
#print Feit.E6TwistedAntiLabelsR52.exponentTable
#print Feit.E6TwistedAntiLabelsR52.listed_exponents
#print Feit.E6TwistedAntiLabelsR52.diagram_exponents
#print Feit.E6TwistedAntiLabelsR52.exponent_even
#print Feit.E6TwistedAntiLabelsR52.exponent_nonnegative
#print Feit.E6TwistedAntiLabelsR52.swapLabel
#print Feit.E6TwistedAntiLabelsR52.swapLabel_involutive
#print Feit.E6TwistedAntiLabelsR52.swapLabel_fixed_iff
#print Feit.E6TwistedAntiLabelsR52.twistedLabelEquiv
#print Feit.E6TwistedAntiLabelsR52.equal_label_card
#print Feit.E6TwistedAntiLabelsR52.unequal_label_card
#print Feit.E6TwistedAntiLabelsR52.unequal_label_not_fixed

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E6TwistedAntiLabelsR52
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
