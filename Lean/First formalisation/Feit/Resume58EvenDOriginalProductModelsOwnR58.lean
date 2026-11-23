import Feit.AxiomGate
import Feit.EvenDOriginalProductModelsR58

/-! First stored audit of concrete constant/varying product Model data. Exact closed math before own; no original dual/series/trace population claim. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDOriginalProductModelsR58.parabolicQuotient,
      `Feit.EvenDOriginalProductModelsR58.constantProductModel,
      `Feit.EvenDOriginalProductModelsR58.varyingProductModel] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalProductModelsR58
feit_report_type Feit.EvenDOriginalProductModelsR58.parabolicQuotient
#print Feit.EvenDOriginalProductModelsR58.parabolicQuotient
feit_report_type Feit.EvenDOriginalProductModelsR58.constantProductModel
#print Feit.EvenDOriginalProductModelsR58.constantProductModel
feit_report_type Feit.EvenDOriginalProductModelsR58.varyingProductModel
#print Feit.EvenDOriginalProductModelsR58.varyingProductModel

feit_report_type Feit.EvenDOriginalProductModelsR58.ImageParabolics
feit_report_type Feit.EvenDOriginalProductModelsR58.ImageParabolics.mk
#print Feit.EvenDOriginalProductModelsR58.ImageParabolics

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
        `Feit.EvenDOriginalProductModelsR58.parabolicQuotient,
      `Feit.EvenDOriginalProductModelsR58.constantProductModel,
      `Feit.EvenDOriginalProductModelsR58.varyingProductModel] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDOriginalProductModelsR58
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
