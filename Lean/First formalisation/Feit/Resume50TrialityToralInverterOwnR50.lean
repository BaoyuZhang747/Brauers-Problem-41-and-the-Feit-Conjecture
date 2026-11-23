import Feit.AxiomGate
import Feit.TrialityToralOriginalInverterMatchedR50

/-! First new-only T5 geometric inverter connection audit. The SAME geometric
Lang inverter is transported to the literal original torus normalizer and
then the full original-S conclusion. Geometric normalizer/fixed-point/finite
torus dictionaries and uniform ordinary DL applicability remain separate.
No retained Lang proof or earlier toral audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.TrialityToralOriginalInverterMatchedR50.original_inverter_coordinates,
      `Feit.TrialityToralOriginalInverterMatchedR50.original_toral_from_geometric_inverter] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityToralOriginalInverterMatchedR50
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityToralOriginalInverterMatchedR50.original_inverter_coordinates
feit_report_type Feit.TrialityToralOriginalInverterMatchedR50.original_inverter_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityToralOriginalInverterMatchedR50.original_toral_from_geometric_inverter
feit_report_type Feit.TrialityToralOriginalInverterMatchedR50.original_toral_from_geometric_inverter

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityToralOriginalInverterMatchedR50] do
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
