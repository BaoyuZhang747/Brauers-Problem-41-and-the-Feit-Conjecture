import Feit.AxiomGate
import Feit.EvenDTrialityLangIncidenceR56

/-! First new-only raw-case application audit. Retained endpoints are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDTrialityLangIncidenceR56.pointOfFactors,
      `Feit.EvenDTrialityLangIncidenceR56.pointOfFactors_toQuotient,
      `Feit.EvenDTrialityLangIncidenceR56.pointOfFactors_toOrbit,
      `Feit.EvenDTrialityLangIncidenceR56.lifted_locus_iff,
      `Feit.EvenDTrialityLangIncidenceR56.initial_lifted_locus_iff] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDTrialityLangIncidenceR56
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityLangIncidenceR56.pointOfFactors
feit_report_type Feit.EvenDTrialityLangIncidenceR56.pointOfFactors
#print Feit.EvenDTrialityLangIncidenceR56.pointOfFactors
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityLangIncidenceR56.pointOfFactors_toQuotient
feit_report_type Feit.EvenDTrialityLangIncidenceR56.pointOfFactors_toQuotient
#print Feit.EvenDTrialityLangIncidenceR56.pointOfFactors_toQuotient
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityLangIncidenceR56.pointOfFactors_toOrbit
feit_report_type Feit.EvenDTrialityLangIncidenceR56.pointOfFactors_toOrbit
#print Feit.EvenDTrialityLangIncidenceR56.pointOfFactors_toOrbit
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityLangIncidenceR56.lifted_locus_iff
feit_report_type Feit.EvenDTrialityLangIncidenceR56.lifted_locus_iff
#print Feit.EvenDTrialityLangIncidenceR56.lifted_locus_iff
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDTrialityLangIncidenceR56.initial_lifted_locus_iff
feit_report_type Feit.EvenDTrialityLangIncidenceR56.initial_lifted_locus_iff
#print Feit.EvenDTrialityLangIncidenceR56.initial_lifted_locus_iff

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDTrialityLangIncidenceR56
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
