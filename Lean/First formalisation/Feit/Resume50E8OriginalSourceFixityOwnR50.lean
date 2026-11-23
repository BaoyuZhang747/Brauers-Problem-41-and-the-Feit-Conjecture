import Feit.AxiomGate
import Feit.E8InvertedOriginalSourceFixityR50

/-! Focused audit of new E8 original inversion/fixity, even-lift period and
same-coordinate lower extension. The exact original torus/duality/unipotent
source applicability remains separate. Limited direct controls are not a
substitute for source review. No old imported proofs are replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8InvertedOriginalSourceFixityR50.original_twisted_lower_fixed,
      `Feit.E8InvertedOriginalSourceFixityR50.original_even_lift_power,
      `Feit.E8InvertedOriginalSourceFixityR50.exists_original_lower_extension] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8InvertedOriginalSourceFixityR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSourceFixityR50.original_twisted_lower_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSourceFixityR50.original_even_lift_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalSourceFixityR50.exists_original_lower_extension
feit_report_type Feit.E8InvertedOriginalSourceFixityR50.original_twisted_lower_fixed
feit_report_type Feit.E8InvertedOriginalSourceFixityR50.original_even_lift_power
feit_report_type Feit.E8InvertedOriginalSourceFixityR50.exists_original_lower_extension

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8InvertedOriginalSourceFixityR50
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
