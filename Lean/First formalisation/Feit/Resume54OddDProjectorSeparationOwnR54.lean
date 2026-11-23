import Feit.AxiomGate
import Feit.OddDOriginalProjectorSeparationR54

/-! First new-only audit of the original same-pair projector separation and field composition.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalProjectorSeparationR54.projectorValue,
      `Feit.OddDOriginalProjectorSeparationR54.projectorValue_galois,
      `Feit.OddDOriginalProjectorSeparationR54.original_fixed_of_beta_fixed,
      `Feit.OddDOriginalProjectorSeparationR54.original_field_le,
      `Feit.OddDOriginalProjectorSeparationR54.graded_closure_formula,
      `Feit.OddDOriginalProjectorSeparationR54.graded_field_le] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalProjectorSeparationR54
feit_report_type Feit.OddDOriginalProjectorSeparationR54.projectorValue
#print Feit.OddDOriginalProjectorSeparationR54.projectorValue
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalProjectorSeparationR54.projectorValue_galois
feit_report_type Feit.OddDOriginalProjectorSeparationR54.projectorValue_galois
#print Feit.OddDOriginalProjectorSeparationR54.projectorValue_galois
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalProjectorSeparationR54.original_fixed_of_beta_fixed
feit_report_type Feit.OddDOriginalProjectorSeparationR54.original_fixed_of_beta_fixed
#print Feit.OddDOriginalProjectorSeparationR54.original_fixed_of_beta_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalProjectorSeparationR54.original_field_le
feit_report_type Feit.OddDOriginalProjectorSeparationR54.original_field_le
#print Feit.OddDOriginalProjectorSeparationR54.original_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalProjectorSeparationR54.graded_closure_formula
feit_report_type Feit.OddDOriginalProjectorSeparationR54.graded_closure_formula
#print Feit.OddDOriginalProjectorSeparationR54.graded_closure_formula
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalProjectorSeparationR54.graded_field_le
feit_report_type Feit.OddDOriginalProjectorSeparationR54.graded_field_le
#print Feit.OddDOriginalProjectorSeparationR54.graded_field_le

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalProjectorSeparationR54] do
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

