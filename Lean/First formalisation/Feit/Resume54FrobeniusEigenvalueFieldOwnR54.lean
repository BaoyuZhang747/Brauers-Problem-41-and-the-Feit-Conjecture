import Feit.AxiomGate
import Feit.FrobeniusEigenvalueFieldR54

/-! First new-only audit of three exact finite-support field deductions.
The actual passed math parent is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.FrobeniusEigenvalueFieldR54.rational_scale_eq_one,
      `Feit.FrobeniusEigenvalueFieldR54.anchor_fixed_of_support,
      `Feit.FrobeniusEigenvalueFieldR54.anchor_mem_of_support_invariant] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.FrobeniusEigenvalueFieldR54
feit_assert_no_direct_conclusion_hypothesis Feit.FrobeniusEigenvalueFieldR54.rational_scale_eq_one
feit_report_type Feit.FrobeniusEigenvalueFieldR54.rational_scale_eq_one
#print Feit.FrobeniusEigenvalueFieldR54.rational_scale_eq_one
feit_assert_no_direct_conclusion_hypothesis Feit.FrobeniusEigenvalueFieldR54.anchor_fixed_of_support
feit_report_type Feit.FrobeniusEigenvalueFieldR54.anchor_fixed_of_support
#print Feit.FrobeniusEigenvalueFieldR54.anchor_fixed_of_support
feit_assert_no_direct_conclusion_hypothesis Feit.FrobeniusEigenvalueFieldR54.anchor_mem_of_support_invariant
feit_report_type Feit.FrobeniusEigenvalueFieldR54.anchor_mem_of_support_invariant
#print Feit.FrobeniusEigenvalueFieldR54.anchor_mem_of_support_invariant

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.FrobeniusEigenvalueFieldR54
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

