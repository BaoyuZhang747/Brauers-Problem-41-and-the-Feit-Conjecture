import Feit.AxiomGate
import Feit.OriginalBDRDesignatedSourceR57

/-! Definition-only audit of the fixed two-parabolic BDR source interface. Full actual types, source proposition and module inventory; no NormalComparisonInput inhabitant or source registration. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OriginalBDRDesignatedSourceR57.RootIn,
      `Feit.OriginalBDRDesignatedSourceR57.MaximalTorus,
      `Feit.OriginalBDRDesignatedSourceR57.PrimeToPSemisimple,
      `Feit.OriginalBDRDesignatedSourceR57.FullCentralizerInLevi,
      `Feit.OriginalBDRDesignatedSourceR57.secondNormalTrace,
      `Feit.OriginalBDRDesignatedSourceR57.seriesFinset,
      `Feit.OriginalBDRDesignatedSourceR57.NormalComparisonInput] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OriginalBDRDesignatedSourceR57
feit_report_type Feit.OriginalBDRDesignatedSourceR57.RootIn
#print Feit.OriginalBDRDesignatedSourceR57.RootIn
feit_report_type Feit.OriginalBDRDesignatedSourceR57.MaximalTorus
#print Feit.OriginalBDRDesignatedSourceR57.MaximalTorus
feit_report_type Feit.OriginalBDRDesignatedSourceR57.PrimeToPSemisimple
#print Feit.OriginalBDRDesignatedSourceR57.PrimeToPSemisimple
feit_report_type Feit.OriginalBDRDesignatedSourceR57.FullCentralizerInLevi
#print Feit.OriginalBDRDesignatedSourceR57.FullCentralizerInLevi
feit_report_type Feit.OriginalBDRDesignatedSourceR57.secondNormalTrace
#print Feit.OriginalBDRDesignatedSourceR57.secondNormalTrace
feit_report_type Feit.OriginalBDRDesignatedSourceR57.seriesFinset
#print Feit.OriginalBDRDesignatedSourceR57.seriesFinset
feit_report_type Feit.OriginalBDRDesignatedSourceR57.NormalComparisonInput
#print Feit.OriginalBDRDesignatedSourceR57.NormalComparisonInput
feit_report_type Feit.OriginalBDRDesignatedSourceR57.CommonParabolics
feit_report_type Feit.OriginalBDRDesignatedSourceR57.CommonParabolics.mk
#print Feit.OriginalBDRDesignatedSourceR57.CommonParabolics
feit_report_type Feit.OriginalBDRDesignatedSourceR57.CommonDualDictionary
feit_report_type Feit.OriginalBDRDesignatedSourceR57.CommonDualDictionary.mk
#print Feit.OriginalBDRDesignatedSourceR57.CommonDualDictionary

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OriginalBDRDesignatedSourceR57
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
