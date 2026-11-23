import Feit.AxiomGate
import Feit.EvenDTrialityVaryingQuotientsR55

/-! First new-only raw-case application audit. Retained endpoints are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDTrialityVaryingQuotientsR55.quotientQ,
      `Feit.EvenDTrialityVaryingQuotientsR55.quotientR0,
      `Feit.EvenDTrialityVaryingQuotientsR55.quotientQG,
      `Feit.EvenDTrialityVaryingQuotientsR55.quotientRG,
      `Feit.EvenDTrialityVaryingQuotientsR55.quotientP,
      `Feit.EvenDTrialityVaryingQuotientsR55.quotientS,
      `Feit.EvenDTrialityVaryingQuotientsR55.toGeometry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDTrialityVaryingQuotientsR55
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingQuotientsR55.quotientQ
feit_report_type Feit.EvenDTrialityVaryingQuotientsR55.quotientQ
#print Feit.EvenDTrialityVaryingQuotientsR55.quotientQ
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingQuotientsR55.quotientR0
feit_report_type Feit.EvenDTrialityVaryingQuotientsR55.quotientR0
#print Feit.EvenDTrialityVaryingQuotientsR55.quotientR0
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingQuotientsR55.quotientQG
feit_report_type Feit.EvenDTrialityVaryingQuotientsR55.quotientQG
#print Feit.EvenDTrialityVaryingQuotientsR55.quotientQG
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingQuotientsR55.quotientRG
feit_report_type Feit.EvenDTrialityVaryingQuotientsR55.quotientRG
#print Feit.EvenDTrialityVaryingQuotientsR55.quotientRG
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingQuotientsR55.quotientP
feit_report_type Feit.EvenDTrialityVaryingQuotientsR55.quotientP
#print Feit.EvenDTrialityVaryingQuotientsR55.quotientP
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingQuotientsR55.quotientS
feit_report_type Feit.EvenDTrialityVaryingQuotientsR55.quotientS
#print Feit.EvenDTrialityVaryingQuotientsR55.quotientS
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityVaryingQuotientsR55.toGeometry
feit_report_type Feit.EvenDTrialityVaryingQuotientsR55.toGeometry
#print Feit.EvenDTrialityVaryingQuotientsR55.toGeometry

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDTrialityVaryingQuotientsR55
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

feit_report_type Feit.EvenDTrialityVaryingQuotientsR55.LocusInput.mk
