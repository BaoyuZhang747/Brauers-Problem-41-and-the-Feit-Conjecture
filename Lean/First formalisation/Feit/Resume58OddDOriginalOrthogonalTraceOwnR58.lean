import Feit.AxiomGate
import Feit.OddDOriginalOrthogonalTraceR58

/-! Focused first-own of the SAME orthogonal trace/Cayley producer.
All twelve public values have strict checks, ordinary types/bodies and individual
telescopes; all ten theorems have controls. Full stored inventory is inspected. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalOrthogonalTraceR58.shift_skew,
      `Feit.OddDOriginalOrthogonalTraceR58.shift_ne_zero,
      `Feit.OddDOriginalOrthogonalTraceR58.exists_skew_trace,
      `Feit.OddDOriginalOrthogonalTraceR58.positive_le_second,
      `Feit.OddDOriginalOrthogonalTraceR58.traceHom,
      `Feit.OddDOriginalOrthogonalTraceR58.traceHom_apply,
      `Feit.OddDOriginalOrthogonalTraceR58.traceHom_cayley,
      `Feit.OddDOriginalOrthogonalTraceR58.traceHom_surjective,
      `Feit.OddDOriginalOrthogonalTraceR58.theta,
      `Feit.OddDOriginalOrthogonalTraceR58.theta_apply,
      `Feit.OddDOriginalOrthogonalTraceR58.theta_order,
      `Feit.OddDOriginalOrthogonalTraceR58.theta_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalOrthogonalTraceR58
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalTraceR58.shift_skew
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalTraceR58.shift_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalTraceR58.exists_skew_trace
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalTraceR58.positive_le_second
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalTraceR58.traceHom_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalTraceR58.traceHom_cayley
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalTraceR58.traceHom_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalTraceR58.theta_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalTraceR58.theta_order
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalTraceR58.theta_field
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.shift_skew
#print Feit.OddDOriginalOrthogonalTraceR58.shift_skew
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.shift_ne_zero
#print Feit.OddDOriginalOrthogonalTraceR58.shift_ne_zero
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.exists_skew_trace
#print Feit.OddDOriginalOrthogonalTraceR58.exists_skew_trace
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.positive_le_second
#print Feit.OddDOriginalOrthogonalTraceR58.positive_le_second
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.traceHom
#print Feit.OddDOriginalOrthogonalTraceR58.traceHom
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.traceHom_apply
#print Feit.OddDOriginalOrthogonalTraceR58.traceHom_apply
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.traceHom_cayley
#print Feit.OddDOriginalOrthogonalTraceR58.traceHom_cayley
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.traceHom_surjective
#print Feit.OddDOriginalOrthogonalTraceR58.traceHom_surjective
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.theta
#print Feit.OddDOriginalOrthogonalTraceR58.theta
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.theta_apply
#print Feit.OddDOriginalOrthogonalTraceR58.theta_apply
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.theta_order
#print Feit.OddDOriginalOrthogonalTraceR58.theta_order
feit_report_type Feit.OddDOriginalOrthogonalTraceR58.theta_field
#print Feit.OddDOriginalOrthogonalTraceR58.theta_field

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalOrthogonalTraceR58.shift_skew,
      `Feit.OddDOriginalOrthogonalTraceR58.shift_ne_zero,
      `Feit.OddDOriginalOrthogonalTraceR58.exists_skew_trace,
      `Feit.OddDOriginalOrthogonalTraceR58.positive_le_second,
      `Feit.OddDOriginalOrthogonalTraceR58.traceHom,
      `Feit.OddDOriginalOrthogonalTraceR58.traceHom_apply,
      `Feit.OddDOriginalOrthogonalTraceR58.traceHom_cayley,
      `Feit.OddDOriginalOrthogonalTraceR58.traceHom_surjective,
      `Feit.OddDOriginalOrthogonalTraceR58.theta,
      `Feit.OddDOriginalOrthogonalTraceR58.theta_apply,
      `Feit.OddDOriginalOrthogonalTraceR58.theta_order,
      `Feit.OddDOriginalOrthogonalTraceR58.theta_field] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalOrthogonalTraceR58] do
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

