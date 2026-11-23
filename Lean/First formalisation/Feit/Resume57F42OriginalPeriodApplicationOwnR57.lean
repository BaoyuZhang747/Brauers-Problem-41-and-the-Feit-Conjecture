import Feit.AxiomGate
import Feit.F42OriginalPeriodApplicationR57

/-! First stored proof check of the two finite period identities and their
application to the same prescribed faithful character. Private polynomial
proofs are included in the full strict inventory, not separately printed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.F42OriginalPeriodApplicationR57.period_thirteen,
      `Feit.F42OriginalPeriodApplicationR57.period_seventeen,
      `Feit.F42OriginalPeriodApplicationR57.periodInputs,
      `Feit.F42OriginalPeriodApplicationR57.original_faithful] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.F42OriginalPeriodApplicationR57
feit_assert_no_direct_conclusion_hypothesis Feit.F42OriginalPeriodApplicationR57.period_thirteen
feit_assert_no_direct_conclusion_hypothesis Feit.F42OriginalPeriodApplicationR57.period_seventeen
feit_assert_no_direct_conclusion_hypothesis Feit.F42OriginalPeriodApplicationR57.periodInputs
feit_assert_no_direct_conclusion_hypothesis Feit.F42OriginalPeriodApplicationR57.original_faithful
feit_report_type Feit.F42OriginalPeriodApplicationR57.period_thirteen
#print Feit.F42OriginalPeriodApplicationR57.period_thirteen
feit_report_type Feit.F42OriginalPeriodApplicationR57.period_seventeen
#print Feit.F42OriginalPeriodApplicationR57.period_seventeen
feit_report_type Feit.F42OriginalPeriodApplicationR57.periodInputs
#print Feit.F42OriginalPeriodApplicationR57.periodInputs
feit_report_type Feit.F42OriginalPeriodApplicationR57.original_faithful
#print Feit.F42OriginalPeriodApplicationR57.original_faithful

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.F42OriginalPeriodApplicationR57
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
