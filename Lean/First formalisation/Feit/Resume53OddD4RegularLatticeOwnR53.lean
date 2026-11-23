import Feit.AxiomGate
import Feit.OddD4OriginalRegularLatticeR53

/-! First new-only strict audit of the three original D4 regular-lattice deductions. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddD4OriginalRegularLatticeR53.integral_diagram_relations,
      `Feit.OddD4OriginalRegularLatticeR53.central_class_compatibility,
      `Feit.OddD4OriginalRegularLatticeR53.rank_one_cube_trivial] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddD4OriginalRegularLatticeR53
#print Feit.OddD4OriginalRegularLatticeR53.Pair
#print Feit.OddD4OriginalRegularLatticeR53.triality
#print Feit.OddD4OriginalRegularLatticeR53.graphSwap
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4OriginalRegularLatticeR53.integral_diagram_relations
feit_report_type Feit.OddD4OriginalRegularLatticeR53.integral_diagram_relations
#print Feit.OddD4OriginalRegularLatticeR53.integral_diagram_relations
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4OriginalRegularLatticeR53.central_class_compatibility
feit_report_type Feit.OddD4OriginalRegularLatticeR53.central_class_compatibility
#print Feit.OddD4OriginalRegularLatticeR53.central_class_compatibility
feit_assert_no_direct_conclusion_hypothesis Feit.OddD4OriginalRegularLatticeR53.rank_one_cube_trivial
feit_report_type Feit.OddD4OriginalRegularLatticeR53.rank_one_cube_trivial
#print Feit.OddD4OriginalRegularLatticeR53.rank_one_cube_trivial

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddD4OriginalRegularLatticeR53] do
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
