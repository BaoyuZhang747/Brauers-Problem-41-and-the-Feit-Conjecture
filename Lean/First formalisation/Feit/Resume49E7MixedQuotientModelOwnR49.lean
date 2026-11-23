import Feit.AxiomGate
import Feit.E7MixedOriginalQuotientModelR49

/-! New-only original quotient audit: sixteen serialized values, four structural
definitions, twelve limited direct controls, one module gate/inventory and four
bounded type reports. The exact D/S=C2 source and same original subgroup/action
binding remain explicit. No prior audit replay or whole mixed-factor claim;
printed elisions remain qualified. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7MixedOriginalQuotientModelR49.original_index_two,
    `Feit.E7MixedOriginalQuotientModelR49.original_action_quotient_fixed,
    `Feit.E7MixedOriginalQuotientModelR49.quotientMap,
    `Feit.E7MixedOriginalQuotientModelR49.quotientMap_apply,
    `Feit.E7MixedOriginalQuotientModelR49.quotientMap_inl,
    `Feit.E7MixedOriginalQuotientModelR49.quotientMap_inr,
    `Feit.E7MixedOriginalQuotientModelR49.quotientMap_surjective,
    `Feit.E7MixedOriginalQuotientModelR49.quotientMap_kernel,
    `Feit.E7MixedOriginalQuotientModelR49.normal,
    `Feit.E7MixedOriginalQuotientModelR49.quotientEquiv,
    `Feit.E7MixedOriginalQuotientModelR49.quotientEquiv_mk,
    `Feit.E7MixedOriginalQuotientModelR49.originalQuotientEquiv,
    `Feit.E7MixedOriginalQuotientModelR49.originalQuotientEquiv_mk,
    `Feit.E7MixedOriginalQuotientModelR49.original_field_coordinates,
    `Feit.E7MixedOriginalQuotientModelR49.original_diagonal_value,
    `Feit.E7MixedOriginalQuotientModelR49.original_diagonal_coordinates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"
feit_assert_module_axioms Feit.E7MixedOriginalQuotientModelR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.original_index_two
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.original_action_quotient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.quotientMap_apply
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.quotientMap_inl
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.quotientMap_inr
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.quotientMap_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.quotientMap_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.quotientEquiv_mk
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.originalQuotientEquiv_mk
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.original_field_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.original_diagonal_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalQuotientModelR49.original_diagonal_coordinates
feit_report_type Feit.E7MixedOriginalQuotientModelR49.original_action_quotient_fixed
feit_report_type Feit.E7MixedOriginalQuotientModelR49.quotientMap_kernel
feit_report_type Feit.E7MixedOriginalQuotientModelR49.originalQuotientEquiv
feit_report_type Feit.E7MixedOriginalQuotientModelR49.original_diagonal_coordinates

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalQuotientModelR49] do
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
