import Feit.AxiomGate
import Feit.B3ConnectedOriginalWeylLineR50
import Feit.B3ConnectedOriginalHLBasisDescentR50
import Feit.B3ConnectedOriginalAverageBasisR50

/-! First new-only connected B3 Weyl/HL source audit. Three actual modules,
22 serialized values,14 limited theorem controls, three gates/inventories
and seven bounded type reports. The full original torus/HL/source application
is separate. No retained twelve-word or other earlier audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.B3ConnectedOriginalWeylLineR50.coordinateLine,
    `Feit.B3ConnectedOriginalWeylLineR50.signedCoordinates,
    `Feit.B3ConnectedOriginalWeylLineR50.original_inverse,
    `Feit.B3ConnectedOriginalWeylLineR50.original_signed_line,
    `Feit.B3ConnectedOriginalWeylLineR50.original_signed_permutation_stabilizer,
    `Feit.B3ConnectedOriginalWeylLineR50.original_coordinate_count,
    `Feit.B3ConnectedOriginalWeylLineR50.lineStabilizer,
    `Feit.B3ConnectedOriginalWeylLineR50.original_stabilizer_card,
    `Feit.B3ConnectedOriginalWeylLineR50.firstSign,
    `Feit.B3ConnectedOriginalWeylLineR50.lastSwap,
    `Feit.B3ConnectedOriginalWeylLineR50.lastSign,
    `Feit.B3ConnectedOriginalWeylLineR50.original_simple_lengths,
    `Feit.B3ConnectedOriginalWeylLineR50.original_simple_relations,
    `Feit.B3ConnectedOriginalHLBasisDescentR50.original_linearIndependent,
    `Feit.B3ConnectedOriginalHLBasisDescentR50.original_card_eq_finrank,
    `Feit.B3ConnectedOriginalHLBasisDescentR50.originalBasis,
    `Feit.B3ConnectedOriginalHLBasisDescentR50.originalBasis_apply,
    `Feit.B3ConnectedOriginalHLBasisDescentR50.original_span,
    `Feit.B3ConnectedOriginalAverageBasisR50.original_average_comparison,
    `Feit.B3ConnectedOriginalAverageBasisR50.originalAverageBasis,
    `Feit.B3ConnectedOriginalAverageBasisR50.originalAverageBasis_apply,
    `Feit.B3ConnectedOriginalAverageBasisR50.original_average_span] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3ConnectedOriginalWeylLineR50
feit_assert_module_axioms Feit.B3ConnectedOriginalHLBasisDescentR50
feit_assert_module_axioms Feit.B3ConnectedOriginalAverageBasisR50

feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalWeylLineR50.original_inverse
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalWeylLineR50.original_signed_line
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalWeylLineR50.original_signed_permutation_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalWeylLineR50.original_coordinate_count
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalWeylLineR50.original_stabilizer_card
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalWeylLineR50.original_simple_lengths
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalWeylLineR50.original_simple_relations
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHLBasisDescentR50.original_linearIndependent
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHLBasisDescentR50.original_card_eq_finrank
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHLBasisDescentR50.originalBasis_apply
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalHLBasisDescentR50.original_span
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalAverageBasisR50.original_average_comparison
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalAverageBasisR50.originalAverageBasis_apply
feit_assert_no_direct_conclusion_hypothesis Feit.B3ConnectedOriginalAverageBasisR50.original_average_span

feit_report_type Feit.B3ConnectedOriginalWeylLineR50.original_signed_permutation_stabilizer
feit_report_type Feit.B3ConnectedOriginalWeylLineR50.original_stabilizer_card
feit_report_type Feit.B3ConnectedOriginalWeylLineR50.original_simple_lengths
feit_report_type Feit.B3ConnectedOriginalHLBasisDescentR50.originalBasis
feit_report_type Feit.B3ConnectedOriginalHLBasisDescentR50.original_span
feit_report_type Feit.B3ConnectedOriginalAverageBasisR50.originalAverageBasis
feit_report_type Feit.B3ConnectedOriginalAverageBasisR50.original_average_comparison

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3ConnectedOriginalWeylLineR50, `Feit.B3ConnectedOriginalHLBasisDescentR50, `Feit.B3ConnectedOriginalAverageBasisR50] do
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
