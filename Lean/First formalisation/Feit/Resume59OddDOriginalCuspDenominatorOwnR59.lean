import Feit.AxiomGate
import Feit.OddDOriginalCuspDenominatorR59

/-! Focused first-own of the original cusp denominator arithmetic. Nine stored
exports, four theorem controls, nine individual telescopes and two Prop-structure
diagnostics. Full optional-value inventory retains all private/generated values. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalCuspDenominatorR59.unitProduct,
      `Feit.OddDOriginalCuspDenominatorR59.ValidFactors,
      `Feit.OddDOriginalCuspDenominatorR59.cuspExponent,
      `Feit.OddDOriginalCuspDenominatorR59.cuspDen,
      `Feit.OddDOriginalCuspDenominatorR59.cuspVand,
      `Feit.OddDOriginalCuspDenominatorR59.cusp_scaled_trailing,
      `Feit.OddDOriginalCuspDenominatorR59.cusp_denominator,
      `Feit.OddDOriginalCuspDenominatorR59.y1_jordan_denominator,
      `Feit.OddDOriginalCuspDenominatorR59.y0_jordan_denominator] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalCuspDenominatorR59
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCuspDenominatorR59.cusp_scaled_trailing
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCuspDenominatorR59.cusp_denominator
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCuspDenominatorR59.y1_jordan_denominator
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalCuspDenominatorR59.y0_jordan_denominator
feit_report_type Feit.OddDOriginalCuspDenominatorR59.unitProduct
#print Feit.OddDOriginalCuspDenominatorR59.unitProduct
feit_report_type Feit.OddDOriginalCuspDenominatorR59.ValidFactors
#print Feit.OddDOriginalCuspDenominatorR59.ValidFactors
feit_report_type Feit.OddDOriginalCuspDenominatorR59.cuspExponent
#print Feit.OddDOriginalCuspDenominatorR59.cuspExponent
feit_report_type Feit.OddDOriginalCuspDenominatorR59.cuspDen
#print Feit.OddDOriginalCuspDenominatorR59.cuspDen
feit_report_type Feit.OddDOriginalCuspDenominatorR59.cuspVand
#print Feit.OddDOriginalCuspDenominatorR59.cuspVand
feit_report_type Feit.OddDOriginalCuspDenominatorR59.cusp_scaled_trailing
#print Feit.OddDOriginalCuspDenominatorR59.cusp_scaled_trailing
feit_report_type Feit.OddDOriginalCuspDenominatorR59.cusp_denominator
#print Feit.OddDOriginalCuspDenominatorR59.cusp_denominator
feit_report_type Feit.OddDOriginalCuspDenominatorR59.y1_jordan_denominator
#print Feit.OddDOriginalCuspDenominatorR59.y1_jordan_denominator
feit_report_type Feit.OddDOriginalCuspDenominatorR59.y0_jordan_denominator
#print Feit.OddDOriginalCuspDenominatorR59.y0_jordan_denominator

-- Raw primitive inputs are Prop structures; no inhabitants are selected.
#print Feit.OddDOriginalCuspDenominatorR59.OriginalCuspInput
#check Feit.OddDOriginalCuspDenominatorR59.OriginalCuspInput.mk
#print Feit.OddDOriginalCuspDenominatorR59.OriginalHookInput
#check Feit.OddDOriginalCuspDenominatorR59.OriginalHookInput.mk

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalCuspDenominatorR59.unitProduct,
      `Feit.OddDOriginalCuspDenominatorR59.ValidFactors,
      `Feit.OddDOriginalCuspDenominatorR59.cuspExponent,
      `Feit.OddDOriginalCuspDenominatorR59.cuspDen,
      `Feit.OddDOriginalCuspDenominatorR59.cuspVand,
      `Feit.OddDOriginalCuspDenominatorR59.cusp_scaled_trailing,
      `Feit.OddDOriginalCuspDenominatorR59.cusp_denominator,
      `Feit.OddDOriginalCuspDenominatorR59.y1_jordan_denominator,
      `Feit.OddDOriginalCuspDenominatorR59.y0_jordan_denominator] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalCuspDenominatorR59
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
