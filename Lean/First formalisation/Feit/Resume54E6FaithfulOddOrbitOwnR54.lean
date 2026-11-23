import Feit.AxiomGate
import Feit.E6FaithfulOddOrbitR54

/-! First new-only audit of the faithful EF23/EF4 same selected orbit construction.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6FaithfulOddOrbitR54.diagonal_nonfixed,
      `Feit.E6FaithfulOddOrbitR54.exists_selected_pair,
      `Feit.E6FaithfulOddOrbitR54.exists_orbit_pairs] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6FaithfulOddOrbitR54
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulOddOrbitR54.diagonal_nonfixed
feit_report_type Feit.E6FaithfulOddOrbitR54.diagonal_nonfixed
#print Feit.E6FaithfulOddOrbitR54.diagonal_nonfixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulOddOrbitR54.exists_selected_pair
feit_report_type Feit.E6FaithfulOddOrbitR54.exists_selected_pair
#print Feit.E6FaithfulOddOrbitR54.exists_selected_pair
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulOddOrbitR54.exists_orbit_pairs
feit_report_type Feit.E6FaithfulOddOrbitR54.exists_orbit_pairs
#print Feit.E6FaithfulOddOrbitR54.exists_orbit_pairs


run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6FaithfulOddOrbitR54] do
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
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

