import Feit.AxiomGate
import Feit.EvenDOriginalSchemeKernelPowerR50

/-! First new-only audit of the exact corrected scheme-to-kernel power join.
One serialized theorem, one limited premise control and qualified bounded
type, one module gate and full inventory. Exact parent must pass first.
The original model/graph/radical application and whole hold remain; no
prior SchemeRoot or R45/R46 audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalSchemeKernelPowerR50.original_corrected_kernel_power] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalSchemeKernelPowerR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSchemeKernelPowerR50.original_corrected_kernel_power
feit_report_type Feit.EvenDOriginalSchemeKernelPowerR50.original_corrected_kernel_power

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalSchemeKernelPowerR50] do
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
