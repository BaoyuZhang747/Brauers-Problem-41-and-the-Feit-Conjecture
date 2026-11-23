import Feit.AxiomGate
import Feit.OriginalBDRActualTorusDataR57

/-! Definition-only audit of the literal actual torus/root dictionary. All fields and full module inventory are covered; no dictionary inhabitant or BDR source clause is asserted. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OriginalBDRActualTorusDataR57.gmCoordinate,
      `Feit.OriginalBDRActualTorusDataR57.unitPoint,
      `Feit.OriginalBDRActualTorusDataR57.unitValue,
      `Feit.OriginalBDRActualTorusDataR57.rootPoint,
      `Feit.OriginalBDRActualTorusDataR57.transportedDual,
      `Feit.OriginalBDRActualTorusDataR57.dualParameter,
      `Feit.OriginalBDRActualTorusDataR57.torusInduction,
      `Feit.OriginalBDRActualTorusDataR57.rationalSeries] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OriginalBDRActualTorusDataR57
feit_report_type Feit.OriginalBDRActualTorusDataR57.gmCoordinate
#print Feit.OriginalBDRActualTorusDataR57.gmCoordinate
feit_report_type Feit.OriginalBDRActualTorusDataR57.unitPoint
#print Feit.OriginalBDRActualTorusDataR57.unitPoint
feit_report_type Feit.OriginalBDRActualTorusDataR57.unitValue
#print Feit.OriginalBDRActualTorusDataR57.unitValue
feit_report_type Feit.OriginalBDRActualTorusDataR57.rootPoint
#print Feit.OriginalBDRActualTorusDataR57.rootPoint
feit_report_type Feit.OriginalBDRActualTorusDataR57.transportedDual
#print Feit.OriginalBDRActualTorusDataR57.transportedDual
feit_report_type Feit.OriginalBDRActualTorusDataR57.dualParameter
#print Feit.OriginalBDRActualTorusDataR57.dualParameter
feit_report_type Feit.OriginalBDRActualTorusDataR57.torusInduction
#print Feit.OriginalBDRActualTorusDataR57.torusInduction
feit_report_type Feit.OriginalBDRActualTorusDataR57.rationalSeries
#print Feit.OriginalBDRActualTorusDataR57.rationalSeries
feit_report_type Feit.OriginalBDRActualTorusDataR57.UnitCoordinates
feit_report_type Feit.OriginalBDRActualTorusDataR57.UnitCoordinates.mk
#print Feit.OriginalBDRActualTorusDataR57.UnitCoordinates
feit_report_type Feit.OriginalBDRActualTorusDataR57.RootGroup
feit_report_type Feit.OriginalBDRActualTorusDataR57.RootGroup.mk
#print Feit.OriginalBDRActualTorusDataR57.RootGroup
feit_report_type Feit.OriginalBDRActualTorusDataR57.RootDatumOn
feit_report_type Feit.OriginalBDRActualTorusDataR57.RootDatumOn.mk
#print Feit.OriginalBDRActualTorusDataR57.RootDatumOn
feit_report_type Feit.OriginalBDRActualTorusDataR57.DualRootData
feit_report_type Feit.OriginalBDRActualTorusDataR57.DualRootData.mk
#print Feit.OriginalBDRActualTorusDataR57.DualRootData
feit_report_type Feit.OriginalBDRActualTorusDataR57.RootsOfUnityIdentification
feit_report_type Feit.OriginalBDRActualTorusDataR57.RootsOfUnityIdentification.mk
#print Feit.OriginalBDRActualTorusDataR57.RootsOfUnityIdentification
feit_report_type Feit.OriginalBDRActualTorusDataR57.TorusRealization
feit_report_type Feit.OriginalBDRActualTorusDataR57.TorusRealization.mk
#print Feit.OriginalBDRActualTorusDataR57.TorusRealization
feit_report_type Feit.OriginalBDRActualTorusDataR57.TorusPair
feit_report_type Feit.OriginalBDRActualTorusDataR57.TorusPair.mk
#print Feit.OriginalBDRActualTorusDataR57.TorusPair
feit_report_type Feit.OriginalBDRActualTorusDataR57.NormCoordinates
feit_report_type Feit.OriginalBDRActualTorusDataR57.NormCoordinates.mk
#print Feit.OriginalBDRActualTorusDataR57.NormCoordinates
feit_report_type Feit.OriginalBDRActualTorusDataR57.TorusFamily
feit_report_type Feit.OriginalBDRActualTorusDataR57.TorusFamily.mk
#print Feit.OriginalBDRActualTorusDataR57.TorusFamily
feit_report_type Feit.OriginalBDRActualTorusDataR57.Characters
feit_report_type Feit.OriginalBDRActualTorusDataR57.Cocharacters

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OriginalBDRActualTorusDataR57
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
