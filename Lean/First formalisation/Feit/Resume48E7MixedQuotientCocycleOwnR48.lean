import Feit.AxiomGate
import Feit.E7MixedQuotientCocycleR48

/-! First focused audit of the new mixed quotient cocycle only.
ROOT separately owns the scalar module and its audit. No old proof or audit
is replayed. Structural source identification remains explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedQuotientCocycleR48.signHom,
      `Feit.E7MixedQuotientCocycleR48.signHom_nat,
      `Feit.E7MixedQuotientCocycleR48.cocycle,
      `Feit.E7MixedQuotientCocycleR48.cocycle_value,
      `Feit.E7MixedQuotientCocycleR48.diagonal,
      `Feit.E7MixedQuotientCocycleR48.fieldParity,
      `Feit.E7MixedQuotientCocycleR48.originalCocycle,
      `Feit.E7MixedQuotientCocycleR48.fieldParity_coordinates,
      `Feit.E7MixedQuotientCocycleR48.original_factor_value,
      `Feit.E7MixedQuotientCocycleR48.original_coordinate_value,
      `Feit.E7MixedQuotientCocycleR48.original_inflation_value] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedQuotientCocycleR48
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedQuotientCocycleR48.cocycle
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedQuotientCocycleR48.originalCocycle
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedQuotientCocycleR48.original_factor_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedQuotientCocycleR48.original_coordinate_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedQuotientCocycleR48.original_inflation_value
feit_report_type Feit.E7MixedQuotientCocycleR48.cocycle
feit_report_type Feit.E7MixedQuotientCocycleR48.originalCocycle
feit_report_type Feit.E7MixedQuotientCocycleR48.original_factor_value
feit_report_type Feit.E7MixedQuotientCocycleR48.original_coordinate_value
feit_report_type Feit.E7MixedQuotientCocycleR48.original_inflation_value
#print Feit.E7MixedQuotientCocycleR48.cocycle
#print Feit.E7MixedQuotientCocycleR48.original_inflation_value

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedQuotientCocycleR48] do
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
