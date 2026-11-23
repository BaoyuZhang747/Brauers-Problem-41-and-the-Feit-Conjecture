import Feit.AxiomGate
import Feit.F4RationalCuspidalRawContextR54

/-! First new-only audit of exact raw context types, the derived consumer and all helper machinery. No ancestor replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.F4RationalCuspidalRawContextR54.RawSyntax.rawNames,
      `Feit.F4RationalCuspidalRawContextR54.RawSyntax.rejectUnresolved,
      `Feit.F4RationalCuspidalRawContextR54.RawSyntax.checkedCaller,
      `Feit.F4RationalCuspidalRawContextR54.RawSyntax.contextType,
      `Feit.F4RationalCuspidalRawContextR54.RawSyntax.elabRawContext,
      `Feit.F4RationalCuspidalRawContextR54.RawSyntax.elabRawApply,
      `Feit.F4RationalCuspidalRawContextR54.RawContext,
      `Feit.F4RationalCuspidalRawContextR54.from_rawContext] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.F4RationalCuspidalRawContextR54
feit_report_type Feit.F4RationalCuspidalRawContextR54.RawSyntax.rawNames
#print Feit.F4RationalCuspidalRawContextR54.RawSyntax.rawNames
feit_report_type Feit.F4RationalCuspidalRawContextR54.RawSyntax.rejectUnresolved
#print Feit.F4RationalCuspidalRawContextR54.RawSyntax.rejectUnresolved
feit_report_type Feit.F4RationalCuspidalRawContextR54.RawSyntax.checkedCaller
#print Feit.F4RationalCuspidalRawContextR54.RawSyntax.checkedCaller
feit_report_type Feit.F4RationalCuspidalRawContextR54.RawSyntax.contextType
#print Feit.F4RationalCuspidalRawContextR54.RawSyntax.contextType
feit_report_type Feit.F4RationalCuspidalRawContextR54.RawSyntax.elabRawContext
#print Feit.F4RationalCuspidalRawContextR54.RawSyntax.elabRawContext
feit_report_type Feit.F4RationalCuspidalRawContextR54.RawSyntax.elabRawApply
#print Feit.F4RationalCuspidalRawContextR54.RawSyntax.elabRawApply
feit_report_type Feit.F4RationalCuspidalRawContextR54.RawContext
#print Feit.F4RationalCuspidalRawContextR54.RawContext
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalRawContextR54.from_rawContext
feit_report_type Feit.F4RationalCuspidalRawContextR54.from_rawContext
#print Feit.F4RationalCuspidalRawContextR54.from_rawContext

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.F4RationalCuspidalRawContextR54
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
