import Feit.AxiomGate
import Feit.E8RealOddOriginalNormalizerProperR50

/-! First focused audit of the three literal real-odd normalizer deductions.
The dual order formulas and original Lang identifications remain precise inputs. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
run_cmd do
  for declaration in #[`Feit.E8RealOddOriginalNormalizerProperR50.original_centralizer_card_bounds,
    `Feit.E8RealOddOriginalNormalizerProperR50.original_dual_centralizer_card_bounds,
    `Feit.E8RealOddOriginalNormalizerProperR50.original_normalizer_proper] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalNormalizerProperR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalNormalizerProperR50.original_centralizer_card_bounds
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalNormalizerProperR50.original_dual_centralizer_card_bounds
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalNormalizerProperR50.original_normalizer_proper
feit_report_type Feit.E8RealOddOriginalNormalizerProperR50.original_centralizer_card_bounds
feit_report_type Feit.E8RealOddOriginalNormalizerProperR50.original_dual_centralizer_card_bounds
feit_report_type Feit.E8RealOddOriginalNormalizerProperR50.original_normalizer_proper

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8RealOddOriginalNormalizerProperR50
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
