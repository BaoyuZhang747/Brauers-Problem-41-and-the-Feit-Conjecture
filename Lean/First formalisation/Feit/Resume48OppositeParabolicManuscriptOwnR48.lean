import Feit.AxiomGate
import Feit.OriginalOppositeParabolicManuscriptR48

/-! First focused audit of the current-manuscript opposite-parabolic
adapter only. The retained original construction and its prior controls
are reused without proof replay or a new audit of old modules. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OriginalOppositeParabolicManuscriptR48.levi_radical_disjoint,
      `Feit.OriginalOppositeParabolicManuscriptR48.opposite_proper,
      `Feit.OriginalOppositeParabolicManuscriptR48.exists_original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OriginalOppositeParabolicManuscriptR48
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalOppositeParabolicManuscriptR48.levi_radical_disjoint
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalOppositeParabolicManuscriptR48.opposite_proper
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalOppositeParabolicManuscriptR48.exists_original_realization
feit_report_type Feit.OriginalOppositeParabolicManuscriptR48.levi_radical_disjoint
feit_report_type Feit.OriginalOppositeParabolicManuscriptR48.opposite_proper
feit_report_type Feit.OriginalOppositeParabolicManuscriptR48.exists_original_realization
#print Feit.OriginalOppositeParabolicManuscriptR48.levi_radical_disjoint
#print Feit.OriginalOppositeParabolicManuscriptR48.opposite_proper

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OriginalOppositeParabolicManuscriptR48] do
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
