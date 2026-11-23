import Feit.AxiomGate
import Feit.OddD4OriginalTrialityAffineR53

/-! First new-only strict audit of the six original D4 triality affine deductions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddD4OriginalTrialityAffineR53.triality_order_and_fixed,
      `Feit.OddD4OriginalTrialityAffineR53.nonzero_orbit,
      `Feit.OddD4OriginalTrialityAffineR53.invariant_nontrivial_exhaustive,
      `Feit.OddD4OriginalTrialityAffineR53.unique_affine_fixed,
      `Feit.OddD4OriginalTrialityAffineR53.actual_unique_affine_fixed,
      `Feit.OddD4OriginalTrialityAffineR53.commuting_map_fixes] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddD4OriginalTrialityAffineR53
#print Feit.OddD4OriginalTrialityAffineR53.Bits
#print Feit.OddD4OriginalTrialityAffineR53.zero
#print Feit.OddD4OriginalTrialityAffineR53.add
#print Feit.OddD4OriginalTrialityAffineR53.tau
#print Feit.OddD4OriginalTrialityAffineR53.action
#print Feit.OddD4OriginalTrialityAffineR53.affine
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4OriginalTrialityAffineR53.triality_order_and_fixed
feit_report_type Feit.OddD4OriginalTrialityAffineR53.triality_order_and_fixed
#print Feit.OddD4OriginalTrialityAffineR53.triality_order_and_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4OriginalTrialityAffineR53.nonzero_orbit
feit_report_type Feit.OddD4OriginalTrialityAffineR53.nonzero_orbit
#print Feit.OddD4OriginalTrialityAffineR53.nonzero_orbit
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4OriginalTrialityAffineR53.invariant_nontrivial_exhaustive
feit_report_type Feit.OddD4OriginalTrialityAffineR53.invariant_nontrivial_exhaustive
#print Feit.OddD4OriginalTrialityAffineR53.invariant_nontrivial_exhaustive
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4OriginalTrialityAffineR53.unique_affine_fixed
feit_report_type Feit.OddD4OriginalTrialityAffineR53.unique_affine_fixed
#print Feit.OddD4OriginalTrialityAffineR53.unique_affine_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4OriginalTrialityAffineR53.actual_unique_affine_fixed
feit_report_type Feit.OddD4OriginalTrialityAffineR53.actual_unique_affine_fixed
#print Feit.OddD4OriginalTrialityAffineR53.actual_unique_affine_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4OriginalTrialityAffineR53.commuting_map_fixes
feit_report_type Feit.OddD4OriginalTrialityAffineR53.commuting_map_fixes
#print Feit.OddD4OriginalTrialityAffineR53.commuting_map_fixes

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddD4OriginalTrialityAffineR53] do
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
