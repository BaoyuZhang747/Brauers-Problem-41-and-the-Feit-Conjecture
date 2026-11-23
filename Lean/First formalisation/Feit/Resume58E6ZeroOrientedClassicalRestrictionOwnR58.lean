import Feit.AxiomGate
import Feit.E6ZeroOrientedClassicalRestrictionR58

/-! First stored proof check of the local classical Jordan comparison and both oriented simple restriction fields. All definitions and Source structure declarations are covered by unfiltered inventory; intrinsic inductive, constructor and recursor declarations are type-only where no stored value exists. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6ZeroOrientedClassicalRestrictionR58.same_parameter_comparison,
      `Feit.E6ZeroOrientedClassicalRestrictionR58.same_restriction_orbit,
      `Feit.E6ZeroOrientedClassicalRestrictionR58.original_restriction_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6ZeroOrientedClassicalRestrictionR58
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrientedClassicalRestrictionR58.same_parameter_comparison
feit_report_type Feit.E6ZeroOrientedClassicalRestrictionR58.same_parameter_comparison
#print Feit.E6ZeroOrientedClassicalRestrictionR58.same_parameter_comparison
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrientedClassicalRestrictionR58.same_restriction_orbit
feit_report_type Feit.E6ZeroOrientedClassicalRestrictionR58.same_restriction_orbit
#print Feit.E6ZeroOrientedClassicalRestrictionR58.same_restriction_orbit
feit_assert_no_direct_conclusion_hypothesis Feit.E6ZeroOrientedClassicalRestrictionR58.original_restriction_field
feit_report_type Feit.E6ZeroOrientedClassicalRestrictionR58.original_restriction_field
#print Feit.E6ZeroOrientedClassicalRestrictionR58.original_restriction_field

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6ZeroOrientedClassicalRestrictionR58] do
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
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Complete-inventory type contains a placeholder: {declaration}"
      match info.value? (allowOpaque := true) with
      | some value =>
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Complete-inventory value contains a placeholder: {declaration}"
      | none =>
        match info with
        | .inductInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ =>
          logInfo m!"FEIT_INVENTORY_TYPE_ONLY {moduleName} {declaration}"
        | _ => throwError "Missing required complete-inventory value {declaration}"
