import Feit.AxiomGate
import Feit.F4OriginalSourceConditionR54

/-! First new-only audit of all eleven raw F4 routes and their exact union. No ancestor replay; every input constructor is type-reported, and the complete module is structurally gated. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.F4OriginalSourceConditionR54.onTrace,
      `Feit.F4OriginalSourceConditionR54.onTraceCharacter,
      `Feit.F4OriginalSourceConditionR54.OrdinaryToral.relation,
      `Feit.F4OriginalSourceConditionR54.OrdinaryNontoral.relation,
      `Feit.F4OriginalSourceConditionR54.ProperLevi.relation,
      `Feit.F4OriginalSourceConditionR54.Principal.relation,
      `Feit.F4OriginalSourceConditionR54.MiddleExchanged.relation,
      `Feit.F4OriginalSourceConditionR54.CoxeterNonreal.relation,
      `Feit.F4OriginalSourceConditionR54.CoxeterB2.relation,
      `Feit.F4OriginalSourceConditionR54.RationalCuspidal.relation,
      `Feit.F4OriginalSourceConditionR54.OddIsolated.relation,
      `Feit.F4OriginalSourceConditionR54.Char2Equal.relation,
      `Feit.F4OriginalSourceConditionR54.Char2Unequal.relation,
      `Feit.F4OriginalSourceConditionR54.full_stabilizer,
      `Feit.F4OriginalSourceConditionR54.source_condition,
      `Feit.F4OriginalSourceConditionR54.has_source] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.F4OriginalSourceConditionR54
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.OrdinaryToral.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.OrdinaryNontoral.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.ProperLevi.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.Principal.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.MiddleExchanged.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.CoxeterNonreal.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.CoxeterB2.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.RationalCuspidal.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.OddIsolated.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.Char2Equal.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.Char2Unequal.relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.full_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.source_condition
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalSourceConditionR54.has_source
feit_report_type Feit.F4OriginalSourceConditionR54.onTrace
#print Feit.F4OriginalSourceConditionR54.onTrace
feit_report_type Feit.F4OriginalSourceConditionR54.onTraceCharacter
#print Feit.F4OriginalSourceConditionR54.onTraceCharacter
feit_report_type Feit.F4OriginalSourceConditionR54.OrdinaryToral.relation
#print Feit.F4OriginalSourceConditionR54.OrdinaryToral.relation
feit_report_type Feit.F4OriginalSourceConditionR54.OrdinaryNontoral.relation
#print Feit.F4OriginalSourceConditionR54.OrdinaryNontoral.relation
feit_report_type Feit.F4OriginalSourceConditionR54.ProperLevi.relation
#print Feit.F4OriginalSourceConditionR54.ProperLevi.relation
feit_report_type Feit.F4OriginalSourceConditionR54.Principal.relation
#print Feit.F4OriginalSourceConditionR54.Principal.relation
feit_report_type Feit.F4OriginalSourceConditionR54.MiddleExchanged.relation
#print Feit.F4OriginalSourceConditionR54.MiddleExchanged.relation
feit_report_type Feit.F4OriginalSourceConditionR54.CoxeterNonreal.relation
#print Feit.F4OriginalSourceConditionR54.CoxeterNonreal.relation
feit_report_type Feit.F4OriginalSourceConditionR54.CoxeterB2.relation
#print Feit.F4OriginalSourceConditionR54.CoxeterB2.relation
feit_report_type Feit.F4OriginalSourceConditionR54.RationalCuspidal.relation
#print Feit.F4OriginalSourceConditionR54.RationalCuspidal.relation
feit_report_type Feit.F4OriginalSourceConditionR54.OddIsolated.relation
#print Feit.F4OriginalSourceConditionR54.OddIsolated.relation
feit_report_type Feit.F4OriginalSourceConditionR54.Char2Equal.relation
#print Feit.F4OriginalSourceConditionR54.Char2Equal.relation
feit_report_type Feit.F4OriginalSourceConditionR54.Char2Unequal.relation
#print Feit.F4OriginalSourceConditionR54.Char2Unequal.relation
feit_report_type Feit.F4OriginalSourceConditionR54.full_stabilizer
#print Feit.F4OriginalSourceConditionR54.full_stabilizer
feit_report_type Feit.F4OriginalSourceConditionR54.source_condition
#print Feit.F4OriginalSourceConditionR54.source_condition
feit_report_type Feit.F4OriginalSourceConditionR54.has_source
#print Feit.F4OriginalSourceConditionR54.has_source
feit_report_type Feit.F4OriginalSourceConditionR54.OrdinaryToral.Input
feit_report_type Feit.F4OriginalSourceConditionR54.OrdinaryToral.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.OrdinaryNontoral.Input
feit_report_type Feit.F4OriginalSourceConditionR54.OrdinaryNontoral.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.ProperLevi.Input
feit_report_type Feit.F4OriginalSourceConditionR54.ProperLevi.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.Principal.Input
feit_report_type Feit.F4OriginalSourceConditionR54.Principal.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.MiddleExchanged.Input
feit_report_type Feit.F4OriginalSourceConditionR54.MiddleExchanged.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.CoxeterNonreal.Input
feit_report_type Feit.F4OriginalSourceConditionR54.CoxeterNonreal.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.CoxeterB2.Input
feit_report_type Feit.F4OriginalSourceConditionR54.CoxeterB2.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.RationalCuspidal.Input
feit_report_type Feit.F4OriginalSourceConditionR54.RationalCuspidal.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.OddIsolated.Input
feit_report_type Feit.F4OriginalSourceConditionR54.OddIsolated.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.Char2Equal.Input
feit_report_type Feit.F4OriginalSourceConditionR54.Char2Equal.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.Char2Unequal.Input
feit_report_type Feit.F4OriginalSourceConditionR54.Char2Unequal.Input.mk
feit_report_type Feit.F4OriginalSourceConditionR54.RawCase

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.F4OriginalSourceConditionR54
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
