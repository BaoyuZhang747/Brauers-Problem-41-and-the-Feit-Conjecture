import Feit.AxiomGate
import Feit.E7MixedChosenCarrierMatchedR49

/-! New-only chosen-phase carrier composition audit. The preceding native
universal return at the SAME j is consumed before the carrier data; lower
Q/line/field and per-carrier return are internal constructions. Original
finite Lang geometry/source application remains separate. No old replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedChosenCarrierMatchedR49.chosen_carrier_finite_cover_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedChosenCarrierMatchedR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedChosenCarrierMatchedR49.chosen_carrier_finite_cover_matched
feit_report_type Feit.E7MixedChosenCarrierMatchedR49.chosen_carrier_finite_cover_matched
#print Feit.E7MixedChosenCarrierMatchedR49.chosen_carrier_finite_cover_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedChosenCarrierMatchedR49] do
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
