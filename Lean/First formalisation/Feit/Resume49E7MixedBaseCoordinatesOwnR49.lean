import Feit.AxiomGate
import Feit.E7MixedOriginalBaseCoordinatesR49

/-! New-only literal mixed base-coordinate audit. Earlier prime/coordinates,
Lang and torus proofs are reused, not replayed. Original source applicability
and the final whole mixed relation remain distinct from this connection. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalBaseCoordinatesR49.coordinates,
      `Feit.E7MixedOriginalBaseCoordinatesR49.inverse_coordinates_value,
      `Feit.E7MixedOriginalBaseCoordinatesR49.baseC,
      `Feit.E7MixedOriginalBaseCoordinatesR49.baseU,
      `Feit.E7MixedOriginalBaseCoordinatesR49.baseDelta,
      `Feit.E7MixedOriginalBaseCoordinatesR49.coordinates_c,
      `Feit.E7MixedOriginalBaseCoordinatesR49.coordinates_u,
      `Feit.E7MixedOriginalBaseCoordinatesR49.coordinates_delta,
      `Feit.E7MixedOriginalBaseCoordinatesR49.baseC_value,
      `Feit.E7MixedOriginalBaseCoordinatesR49.baseU_value,
      `Feit.E7MixedOriginalBaseCoordinatesR49.baseDelta_value,
      `Feit.E7MixedOriginalBaseCoordinatesR49.original_base_words] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalBaseCoordinatesR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalBaseCoordinatesR49.coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalBaseCoordinatesR49.original_base_words
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalBaseCoordinatesR49.baseC_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalBaseCoordinatesR49.baseDelta_value
feit_report_type Feit.E7MixedOriginalBaseCoordinatesR49.coordinates
feit_report_type Feit.E7MixedOriginalBaseCoordinatesR49.original_base_words
#print Feit.E7MixedOriginalBaseCoordinatesR49.coordinates

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E7MixedOriginalBaseCoordinatesR49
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
