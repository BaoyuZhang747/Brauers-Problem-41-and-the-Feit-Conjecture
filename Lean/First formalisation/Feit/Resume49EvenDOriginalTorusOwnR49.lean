import Feit.AxiomGate
import Feit.EvenDOriginalTorusLeviR49

/-! Only the new same-original-element torus caller. Actual type-D root
coordinates, finite-point properness and the other D1 branches remain separate.
No replay of the passed cocharacter/graph/diagonal audit. Printed types may
elide; one serialized value, module gate, limited direct-premise control and
complete inventory are checked independently of the type display. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalTorusLeviR49.original_nonidentity_centralizer_is_proper_Levi] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalTorusLeviR49
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalTorusLeviR49.original_nonidentity_centralizer_is_proper_Levi
feit_report_type Feit.EvenDOriginalTorusLeviR49.original_nonidentity_centralizer_is_proper_Levi

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalTorusLeviR49] do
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
