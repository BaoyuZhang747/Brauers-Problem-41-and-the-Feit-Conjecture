import Feit.AxiomGate
import Feit.E8InvertedOriginalOppositionSquareR50

/-! New-only audit of the original canonical opposition-square connection.
Four stored values, one module gate/inventory, three limited controls and two
qualified20k type reports. Both old longest-square proofs and representative
defect proofs are reused without audit replay. Actual root/Levi applicability
remains a separate precise original source dictionary. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E8InvertedOriginalOppositionSquareR50.original_longest_commute,
      `Feit.E8InvertedOriginalOppositionSquareR50.original_opposition_square,
      `Feit.E8InvertedOriginalOppositionSquareR50.original_lift_square_torus,
      `Feit.E8InvertedOriginalOppositionSquareR50.original_lift_square_levi] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8InvertedOriginalOppositionSquareR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOppositionSquareR50.original_longest_commute
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOppositionSquareR50.original_opposition_square
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOppositionSquareR50.original_lift_square_levi
feit_report_type Feit.E8InvertedOriginalOppositionSquareR50.original_opposition_square
feit_report_type Feit.E8InvertedOriginalOppositionSquareR50.original_lift_square_levi

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8InvertedOriginalOppositionSquareR50] do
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
