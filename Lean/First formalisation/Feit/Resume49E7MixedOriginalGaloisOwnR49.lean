import Feit.AxiomGate
import Feit.E7MixedOriginalGaloisR49

/-! First new-only audit of canonical same-X coefficient return traces and
its original projective-upper consumer. Earlier actual Galois matrix and
mixed covariance/cocycle audits are reused, with no whole matched claim. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalReturnTraceR49.selected_trace_value,
      `Feit.E7MixedOriginalReturnTraceR49.selected_fixed_trace,
      `Feit.E7MixedOriginalReturnTraceR49.returnCoefficient,
      `Feit.E7MixedOriginalReturnTraceR49.returnCoefficient_normal,
      `Feit.E7MixedOriginalReturnTraceR49.original_return_trace,
      `Feit.E7MixedOriginalReturnTraceR49.returnCoefficient_eq_one,
      `Feit.E7MixedOriginalGaloisR49.original_selected_upper_return] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalReturnTraceR49
feit_assert_module_axioms Feit.E7MixedOriginalGaloisR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalReturnTraceR49.selected_trace_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalReturnTraceR49.selected_fixed_trace
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalReturnTraceR49.original_return_trace
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalGaloisR49.original_selected_upper_return
feit_report_type Feit.E7MixedOriginalReturnTraceR49.selected_trace_value
feit_report_type Feit.E7MixedOriginalReturnTraceR49.selected_fixed_trace
feit_report_type Feit.E7MixedOriginalReturnTraceR49.returnCoefficient
feit_report_type Feit.E7MixedOriginalReturnTraceR49.returnCoefficient_normal
feit_report_type Feit.E7MixedOriginalReturnTraceR49.original_return_trace
feit_report_type Feit.E7MixedOriginalReturnTraceR49.returnCoefficient_eq_one
feit_report_type Feit.E7MixedOriginalGaloisR49.original_selected_upper_return
#print Feit.E7MixedOriginalReturnTraceR49.original_return_trace
#print Feit.E7MixedOriginalGaloisR49.original_selected_upper_return

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalReturnTraceR49, `Feit.E7MixedOriginalGaloisR49] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
