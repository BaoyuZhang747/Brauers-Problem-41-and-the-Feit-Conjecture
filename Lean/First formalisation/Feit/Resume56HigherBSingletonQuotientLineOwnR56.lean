import Feit.AxiomGate
import Feit.HigherBSingletonQuotientLineR56

/-! First new-only audit of the actual unique quotient line, inflation kernel and GL3 square-class test.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonQuotientLineR56.exists_unique_quotient_line,
      `Feit.HigherBSingletonQuotientLineR56.quotientLine,
      `Feit.HigherBSingletonQuotientLineR56.quotientLine_ne_one,
      `Feit.HigherBSingletonQuotientLineR56.quotientLine_unique,
      `Feit.HigherBSingletonQuotientLineR56.quotientLine_injective,
      `Feit.HigherBSingletonQuotientLineR56.inflatedLine,
      `Feit.HigherBSingletonQuotientLineR56.inflatedLine_kernel,
      `Feit.HigherBSingletonQuotientLineR56.normalBlock_value_eq_one_iff] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonQuotientLineR56
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonQuotientLineR56.exists_unique_quotient_line
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonQuotientLineR56.quotientLine_ne_one
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonQuotientLineR56.quotientLine_unique
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonQuotientLineR56.quotientLine_injective
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonQuotientLineR56.inflatedLine_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonQuotientLineR56.normalBlock_value_eq_one_iff
feit_report_type Feit.HigherBSingletonQuotientLineR56.exists_unique_quotient_line
#print Feit.HigherBSingletonQuotientLineR56.exists_unique_quotient_line
feit_report_type Feit.HigherBSingletonQuotientLineR56.quotientLine
#print Feit.HigherBSingletonQuotientLineR56.quotientLine
feit_report_type Feit.HigherBSingletonQuotientLineR56.quotientLine_ne_one
#print Feit.HigherBSingletonQuotientLineR56.quotientLine_ne_one
feit_report_type Feit.HigherBSingletonQuotientLineR56.quotientLine_unique
#print Feit.HigherBSingletonQuotientLineR56.quotientLine_unique
feit_report_type Feit.HigherBSingletonQuotientLineR56.quotientLine_injective
#print Feit.HigherBSingletonQuotientLineR56.quotientLine_injective
feit_report_type Feit.HigherBSingletonQuotientLineR56.inflatedLine
#print Feit.HigherBSingletonQuotientLineR56.inflatedLine
feit_report_type Feit.HigherBSingletonQuotientLineR56.inflatedLine_kernel
#print Feit.HigherBSingletonQuotientLineR56.inflatedLine_kernel
feit_report_type Feit.HigherBSingletonQuotientLineR56.normalBlock_value_eq_one_iff
#print Feit.HigherBSingletonQuotientLineR56.normalBlock_value_eq_one_iff

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonQuotientLineR56.exists_unique_quotient_line,
      `Feit.HigherBSingletonQuotientLineR56.quotientLine,
      `Feit.HigherBSingletonQuotientLineR56.quotientLine_ne_one,
      `Feit.HigherBSingletonQuotientLineR56.quotientLine_unique,
      `Feit.HigherBSingletonQuotientLineR56.quotientLine_injective,
      `Feit.HigherBSingletonQuotientLineR56.inflatedLine,
      `Feit.HigherBSingletonQuotientLineR56.inflatedLine_kernel,
      `Feit.HigherBSingletonQuotientLineR56.normalBlock_value_eq_one_iff] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonQuotientLineR56] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

