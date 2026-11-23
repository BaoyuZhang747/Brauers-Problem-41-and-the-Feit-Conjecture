import Feit.AxiomGate
import Feit.EvenDOriginalProductQuotientsR58

/-! First stored audit of exact original product quotient reindexing and map/action/orbit squares. Parent FULL and exact new math before own; no original comparison population claim. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.EvenDOriginalProductQuotientsR58.product_radical_factor,
      `Feit.EvenDOriginalProductQuotientsR58.product_levi_factor,
      `Feit.EvenDOriginalProductQuotientsR58.radicalQuotient,
      `Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient,
      `Feit.EvenDOriginalProductQuotientsR58.radicalQuotientIso,
      `Feit.EvenDOriginalProductQuotientsR58.intersectionQuotientIso,
      `Feit.EvenDOriginalProductQuotientsR58.radicalQuotient_square,
      `Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient_square,
      `Feit.EvenDOriginalProductQuotientsR58.radicalQuotient_action,
      `Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient_action,
      `Feit.EvenDOriginalProductQuotientsR58.orbit_square] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalProductQuotientsR58
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProductQuotientsR58.product_radical_factor
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProductQuotientsR58.product_levi_factor
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProductQuotientsR58.radicalQuotient_square
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient_square
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProductQuotientsR58.radicalQuotient_action
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient_action
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalProductQuotientsR58.orbit_square
feit_report_type Feit.EvenDOriginalProductQuotientsR58.product_radical_factor
#print Feit.EvenDOriginalProductQuotientsR58.product_radical_factor
feit_report_type Feit.EvenDOriginalProductQuotientsR58.product_levi_factor
#print Feit.EvenDOriginalProductQuotientsR58.product_levi_factor
feit_report_type Feit.EvenDOriginalProductQuotientsR58.radicalQuotient
#print Feit.EvenDOriginalProductQuotientsR58.radicalQuotient
feit_report_type Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient
#print Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient
feit_report_type Feit.EvenDOriginalProductQuotientsR58.radicalQuotientIso
#print Feit.EvenDOriginalProductQuotientsR58.radicalQuotientIso
feit_report_type Feit.EvenDOriginalProductQuotientsR58.intersectionQuotientIso
#print Feit.EvenDOriginalProductQuotientsR58.intersectionQuotientIso
feit_report_type Feit.EvenDOriginalProductQuotientsR58.radicalQuotient_square
#print Feit.EvenDOriginalProductQuotientsR58.radicalQuotient_square
feit_report_type Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient_square
#print Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient_square
feit_report_type Feit.EvenDOriginalProductQuotientsR58.radicalQuotient_action
#print Feit.EvenDOriginalProductQuotientsR58.radicalQuotient_action
feit_report_type Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient_action
#print Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient_action
feit_report_type Feit.EvenDOriginalProductQuotientsR58.orbit_square
#print Feit.EvenDOriginalProductQuotientsR58.orbit_square


-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
        `Feit.EvenDOriginalProductQuotientsR58.product_radical_factor,
      `Feit.EvenDOriginalProductQuotientsR58.product_levi_factor,
      `Feit.EvenDOriginalProductQuotientsR58.radicalQuotient,
      `Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient,
      `Feit.EvenDOriginalProductQuotientsR58.radicalQuotientIso,
      `Feit.EvenDOriginalProductQuotientsR58.intersectionQuotientIso,
      `Feit.EvenDOriginalProductQuotientsR58.radicalQuotient_square,
      `Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient_square,
      `Feit.EvenDOriginalProductQuotientsR58.radicalQuotient_action,
      `Feit.EvenDOriginalProductQuotientsR58.intersectionQuotient_action,
      `Feit.EvenDOriginalProductQuotientsR58.orbit_square] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.EvenDOriginalProductQuotientsR58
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
