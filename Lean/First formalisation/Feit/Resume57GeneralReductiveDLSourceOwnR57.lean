import Feit.AxiomGate
import Feit.GeneralReductiveDLSourceR57

/-! First audit of a definition-only precise background interface. No ConstructionInput/OrdinaryInput inhabitant. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety,
      `Feit.GeneralReductiveDLSourceR57.Unipotent,
      `Feit.GeneralReductiveDLSourceR57.NormalIn,
      `Feit.GeneralReductiveDLSourceR57.Reductive,
      `Feit.GeneralReductiveDLSourceR57.IsUnipotentRadical,
      `Feit.GeneralReductiveDLSourceR57.CompleteQuotient,
      `Feit.GeneralReductiveDLSourceR57.ConstructionInput,
      `Feit.GeneralReductiveDLSourceR57.OrdinaryInput] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.GeneralReductiveDLSourceR57
feit_report_type Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety
#print Feit.GeneralReductiveDLSourceR57.ConnectedGroupVariety
feit_report_type Feit.GeneralReductiveDLSourceR57.Unipotent
#print Feit.GeneralReductiveDLSourceR57.Unipotent
feit_report_type Feit.GeneralReductiveDLSourceR57.NormalIn
#print Feit.GeneralReductiveDLSourceR57.NormalIn
feit_report_type Feit.GeneralReductiveDLSourceR57.Reductive
#print Feit.GeneralReductiveDLSourceR57.Reductive
feit_report_type Feit.GeneralReductiveDLSourceR57.IsUnipotentRadical
#print Feit.GeneralReductiveDLSourceR57.IsUnipotentRadical
feit_report_type Feit.GeneralReductiveDLSourceR57.CompleteQuotient
#print Feit.GeneralReductiveDLSourceR57.CompleteQuotient
feit_report_type Feit.GeneralReductiveDLSourceR57.ConstructionInput
#print Feit.GeneralReductiveDLSourceR57.ConstructionInput
feit_report_type Feit.GeneralReductiveDLSourceR57.OrdinaryInput
#print Feit.GeneralReductiveDLSourceR57.OrdinaryInput

feit_report_type Feit.GeneralReductiveDLSourceR57.Model
feit_report_type Feit.GeneralReductiveDLSourceR57.Model.mk
feit_report_type Feit.GeneralReductiveDLSourceR57.PublishedSource
feit_report_type Feit.GeneralReductiveDLSourceR57.PublishedSource.mk
#print Feit.GeneralReductiveDLSourceR57.Model
#print Feit.GeneralReductiveDLSourceR57.PublishedSource

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.GeneralReductiveDLSourceR57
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
