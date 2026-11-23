import Feit.AxiomGate
import Feit.EvenDTrialityA2OriginalNormR51

/-! First new-only audit of the original A2 norm and coordinate cube deduction. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDTrialityA2OriginalNormR51.original_A2_norm_columns,
      `Feit.EvenDTrialityA2OriginalNormR51.original_lattice_norm_in_roots,
      `Feit.EvenDTrialityA2OriginalNormR51.original_coordinate_cubes] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDTrialityA2OriginalNormR51
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA2OriginalNormR51.original_A2_norm_columns
feit_report_type Feit.EvenDTrialityA2OriginalNormR51.original_A2_norm_columns
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA2OriginalNormR51.original_lattice_norm_in_roots
feit_report_type Feit.EvenDTrialityA2OriginalNormR51.original_lattice_norm_in_roots
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityA2OriginalNormR51.original_coordinate_cubes
feit_report_type Feit.EvenDTrialityA2OriginalNormR51.original_coordinate_cubes
#print Feit.EvenDTrialityA2OriginalNormR51.original_coordinate_cubes

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDTrialityA2OriginalNormR51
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
