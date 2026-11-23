import Feit.AxiomGate
import Feit.TrialityOriginalLowerEquivalenceR49
import Feit.TrialityOriginalLeviNormalizedCoprimeR49

/-! New-only exact original lower equivalence and final same-word caller.
Two stored values, two module gates/inventories, one limited final direct
control and two qualified20k type reports. Original group/series data now
constructs the lower coordinates and normalized word internally; Dm is
indexed by those SAME choices. Finite-model/cohomology/ordinary comparison
and original finite properness remain source applications. Earlier actual
normalization and coordinate audits are not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityOriginalLowerEquivalenceR49.original_lower_coordinates,
    `Feit.TrialityOriginalLeviNormalizedCoprimeR49.original_coprime_from_original_data] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalLowerEquivalenceR49
feit_assert_module_axioms Feit.TrialityOriginalLeviNormalizedCoprimeR49
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalLeviNormalizedCoprimeR49.original_coprime_from_original_data
feit_report_type Feit.TrialityOriginalLowerEquivalenceR49.original_lower_coordinates
feit_report_type Feit.TrialityOriginalLeviNormalizedCoprimeR49.original_coprime_from_original_data

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalLowerEquivalenceR49,
    `Feit.TrialityOriginalLeviNormalizedCoprimeR49] do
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
