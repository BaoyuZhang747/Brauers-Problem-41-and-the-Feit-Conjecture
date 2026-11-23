import Feit.AxiomGate
import Feit.OddDEqualCuspLabelInvarianceR57

/-! First new-only audit of the exact equal-cusp/staircase label calculation.
All six public theorems are selected, controlled and printed with individual
telescopes; every private/generated stored expression is inspected. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDEqualCuspLabelInvarianceR57.graph_cusp_fixed,
      `Feit.OddDEqualCuspLabelInvarianceR57.dual_staircase_fixed,
      `Feit.OddDEqualCuspLabelInvarianceR57.coefficient_cusp_fixed,
      `Feit.OddDEqualCuspLabelInvarianceR57.coefficient_staircase_fixed,
      `Feit.OddDEqualCuspLabelInvarianceR57.tuple_transport_fixed,
      `Feit.OddDEqualCuspLabelInvarianceR57.tuple_coefficient_fixed] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDEqualCuspLabelInvarianceR57
feit_assert_no_direct_conclusion_hypothesis Feit.OddDEqualCuspLabelInvarianceR57.graph_cusp_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddDEqualCuspLabelInvarianceR57.dual_staircase_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddDEqualCuspLabelInvarianceR57.coefficient_cusp_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddDEqualCuspLabelInvarianceR57.coefficient_staircase_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddDEqualCuspLabelInvarianceR57.tuple_transport_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddDEqualCuspLabelInvarianceR57.tuple_coefficient_fixed
feit_report_type Feit.OddDEqualCuspLabelInvarianceR57.graph_cusp_fixed
#print Feit.OddDEqualCuspLabelInvarianceR57.graph_cusp_fixed
feit_report_type Feit.OddDEqualCuspLabelInvarianceR57.dual_staircase_fixed
#print Feit.OddDEqualCuspLabelInvarianceR57.dual_staircase_fixed
feit_report_type Feit.OddDEqualCuspLabelInvarianceR57.coefficient_cusp_fixed
#print Feit.OddDEqualCuspLabelInvarianceR57.coefficient_cusp_fixed
feit_report_type Feit.OddDEqualCuspLabelInvarianceR57.coefficient_staircase_fixed
#print Feit.OddDEqualCuspLabelInvarianceR57.coefficient_staircase_fixed
feit_report_type Feit.OddDEqualCuspLabelInvarianceR57.tuple_transport_fixed
#print Feit.OddDEqualCuspLabelInvarianceR57.tuple_transport_fixed
feit_report_type Feit.OddDEqualCuspLabelInvarianceR57.tuple_coefficient_fixed
#print Feit.OddDEqualCuspLabelInvarianceR57.tuple_coefficient_fixed

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDEqualCuspLabelInvarianceR57.graph_cusp_fixed,
      `Feit.OddDEqualCuspLabelInvarianceR57.dual_staircase_fixed,
      `Feit.OddDEqualCuspLabelInvarianceR57.coefficient_cusp_fixed,
      `Feit.OddDEqualCuspLabelInvarianceR57.coefficient_staircase_fixed,
      `Feit.OddDEqualCuspLabelInvarianceR57.tuple_transport_fixed,
      `Feit.OddDEqualCuspLabelInvarianceR57.tuple_coefficient_fixed] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDEqualCuspLabelInvarianceR57] do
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

