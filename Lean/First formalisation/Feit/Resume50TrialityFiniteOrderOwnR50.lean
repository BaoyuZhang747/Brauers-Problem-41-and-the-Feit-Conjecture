import Feit.AxiomGate
import Feit.TrialityOriginalFiniteOrderProperR50

/-! New-only same-model finite-order properness and original conclusion.
Four stored values, one gate/inventory, three limited controls and three
qualified20k type reports plus the small primePart definition. Original
MT order inputs, chosen-Levi root datum and Frobenius/base-field allocation
remain separate source applications. Prior root/actor/data audit not replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.TrialityOriginalFiniteOrderProperR50.primePart,
    `Feit.TrialityOriginalFiniteOrderProperR50.original_finite_orders_ne,
    `Feit.TrialityOriginalFiniteOrderProperR50.proper_of_original_coordinates,
    `Feit.TrialityOriginalFiniteOrderProperR50.original_coprime_from_finite_orders] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalFiniteOrderProperR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFiniteOrderProperR50.original_finite_orders_ne
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFiniteOrderProperR50.proper_of_original_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalFiniteOrderProperR50.original_coprime_from_finite_orders
feit_report_type Feit.TrialityOriginalFiniteOrderProperR50.original_finite_orders_ne
feit_report_type Feit.TrialityOriginalFiniteOrderProperR50.proper_of_original_coordinates
feit_report_type Feit.TrialityOriginalFiniteOrderProperR50.original_coprime_from_finite_orders
#print Feit.TrialityOriginalFiniteOrderProperR50.primePart

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalFiniteOrderProperR50] do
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
