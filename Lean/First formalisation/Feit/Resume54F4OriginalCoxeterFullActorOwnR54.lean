import Feit.AxiomGate
import Feit.F4OriginalCoxeterFullActorR54

/-! First new-only audit of the same-pair F4 Coxeter full-actor adapter and its two raw callers. No ancestor proof audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.F4OriginalCoxeterFullActorR54.realization,
      `Feit.F4OriginalCoxeterFullActorR54.realization_upper,
      `Feit.F4OriginalCoxeterFullActorR54.realization_lower,
      `Feit.F4OriginalCoxeterFullActorR54.of_conclusion,
      `Feit.F4OriginalCoxeterFullActorR54.nonreal_relation,
      `Feit.F4OriginalCoxeterFullActorR54.b2_relation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.F4OriginalCoxeterFullActorR54
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterFullActorR54.realization_upper
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterFullActorR54.realization_lower
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterFullActorR54.of_conclusion
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterFullActorR54.nonreal_relation
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalCoxeterFullActorR54.b2_relation
feit_report_type Feit.F4OriginalCoxeterFullActorR54.realization
feit_report_type Feit.F4OriginalCoxeterFullActorR54.realization_upper
feit_report_type Feit.F4OriginalCoxeterFullActorR54.realization_lower
feit_report_type Feit.F4OriginalCoxeterFullActorR54.of_conclusion
feit_report_type Feit.F4OriginalCoxeterFullActorR54.nonreal_relation
feit_report_type Feit.F4OriginalCoxeterFullActorR54.b2_relation
#print Feit.F4OriginalCoxeterFullActorR54.realization
#print Feit.F4OriginalCoxeterFullActorR54.realization_upper
#print Feit.F4OriginalCoxeterFullActorR54.realization_lower
#print Feit.F4OriginalCoxeterFullActorR54.of_conclusion
#print Feit.F4OriginalCoxeterFullActorR54.nonreal_relation
#print Feit.F4OriginalCoxeterFullActorR54.b2_relation

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.F4OriginalCoxeterFullActorR54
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
