import Feit.AxiomGate
import Feit.HeckeFullTwistScalarR53

/-! First new-only stored-expression and focused semantic audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.HeckeFullTwistScalarR53.exponent,
      `Feit.HeckeFullTwistScalarR53.tableau_sum,
      `Feit.HeckeFullTwistScalarR53.individual_eigenvalue,
      `Feit.HeckeFullTwistScalarR53.same_basis_product_scalar,
      `Feit.HeckeFullTwistScalarR53.same_component_full_twist] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HeckeFullTwistScalarR53
#print Feit.HeckeFullTwistScalarR53.exponent
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistScalarR53.tableau_sum
feit_report_type Feit.HeckeFullTwistScalarR53.tableau_sum
#print Feit.HeckeFullTwistScalarR53.tableau_sum
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistScalarR53.individual_eigenvalue
feit_report_type Feit.HeckeFullTwistScalarR53.individual_eigenvalue
#print Feit.HeckeFullTwistScalarR53.individual_eigenvalue
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistScalarR53.same_basis_product_scalar
feit_report_type Feit.HeckeFullTwistScalarR53.same_basis_product_scalar
#print Feit.HeckeFullTwistScalarR53.same_basis_product_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistScalarR53.same_component_full_twist
feit_report_type Feit.HeckeFullTwistScalarR53.same_component_full_twist
#print Feit.HeckeFullTwistScalarR53.same_component_full_twist

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HeckeFullTwistScalarR53] do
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
        throwError "Inventory type contains placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains placeholder: {declaration}"
