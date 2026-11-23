import Feit.AxiomGate
import Feit.HigherBSymplecticUnipotentSourceR57

/-! First audit of a definition-only precise background interface. No RationalValueInput/AutomorphismInput inhabitant; same actual Sp/DL domain. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.HigherBSymplecticUnipotentSourceR57.FactorIndex,
      `Feit.HigherBSymplecticUnipotentSourceR57.geometricMatrix,
      `Feit.HigherBSymplecticUnipotentSourceR57.IsTorus,
      `Feit.HigherBSymplecticUnipotentSourceR57.torusFiniteEquiv,
      `Feit.HigherBSymplecticUnipotentSourceR57.TorusModels,
      `Feit.HigherBSymplecticUnipotentSourceR57.torusCharacter,
      `Feit.HigherBSymplecticUnipotentSourceR57.Occurs,
      `Feit.HigherBSymplecticUnipotentSourceR57.UnipotentCharacter,
      `Feit.HigherBSymplecticUnipotentSourceR57.RationalValueInput,
      `Feit.HigherBSymplecticUnipotentSourceR57.AutomorphismInput] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSymplecticUnipotentSourceR57
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.FactorIndex
#print Feit.HigherBSymplecticUnipotentSourceR57.FactorIndex
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.geometricMatrix
#print Feit.HigherBSymplecticUnipotentSourceR57.geometricMatrix
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.IsTorus
#print Feit.HigherBSymplecticUnipotentSourceR57.IsTorus
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.torusFiniteEquiv
#print Feit.HigherBSymplecticUnipotentSourceR57.torusFiniteEquiv
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.TorusModels
#print Feit.HigherBSymplecticUnipotentSourceR57.TorusModels
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.torusCharacter
#print Feit.HigherBSymplecticUnipotentSourceR57.torusCharacter
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.Occurs
#print Feit.HigherBSymplecticUnipotentSourceR57.Occurs
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.UnipotentCharacter
#print Feit.HigherBSymplecticUnipotentSourceR57.UnipotentCharacter
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.RationalValueInput
#print Feit.HigherBSymplecticUnipotentSourceR57.RationalValueInput
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.AutomorphismInput
#print Feit.HigherBSymplecticUnipotentSourceR57.AutomorphismInput

feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.Model
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.Model.mk
#print Feit.HigherBSymplecticUnipotentSourceR57.Model
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.TorusIndex
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.TorusIndex.mk
#print Feit.HigherBSymplecticUnipotentSourceR57.TorusIndex
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.TorusRealization
feit_report_type Feit.HigherBSymplecticUnipotentSourceR57.TorusRealization.mk
#print Feit.HigherBSymplecticUnipotentSourceR57.TorusRealization

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSymplecticUnipotentSourceR57.FactorIndex,
      `Feit.HigherBSymplecticUnipotentSourceR57.geometricMatrix,
      `Feit.HigherBSymplecticUnipotentSourceR57.IsTorus,
      `Feit.HigherBSymplecticUnipotentSourceR57.torusFiniteEquiv,
      `Feit.HigherBSymplecticUnipotentSourceR57.TorusModels,
      `Feit.HigherBSymplecticUnipotentSourceR57.torusCharacter,
      `Feit.HigherBSymplecticUnipotentSourceR57.Occurs,
      `Feit.HigherBSymplecticUnipotentSourceR57.UnipotentCharacter,
      `Feit.HigherBSymplecticUnipotentSourceR57.RationalValueInput,
      `Feit.HigherBSymplecticUnipotentSourceR57.AutomorphismInput] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.HigherBSymplecticUnipotentSourceR57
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
