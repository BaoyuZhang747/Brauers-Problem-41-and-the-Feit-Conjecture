import Feit.AxiomGate
import Feit.EvenDOriginalPlaneTorusInversionR50

/-! First audit of the same-plane geometric inversion deduction only.
One serialized value, limited control, qualified20k type report, gate and
inventory. Actual original plane/ambient embedding and torus application
remain explicit; no old graph or cyclic-symmetry proof is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalPlaneTorusInversionR50.original_plane_symmetry_inverts] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalPlaneTorusInversionR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalPlaneTorusInversionR50.original_plane_symmetry_inverts
feit_report_type Feit.EvenDOriginalPlaneTorusInversionR50.original_plane_symmetry_inverts

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalPlaneTorusInversionR50] do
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
