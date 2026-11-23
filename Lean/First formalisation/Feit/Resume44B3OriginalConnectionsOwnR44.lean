import Feit.AxiomGate
import Feit.B3PairedStabilizerR44
import Feit.B3FaithfulSemidirectR44
import Feit.B3CliffordFactorKernelR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Only the three new R44 faithful original connection modules; no R43 replay. -/

run_cmd do
  for declaration in #[`Feit.B3PairedStabilizerR44.InnerFieldDiagonalNormalForm, `Feit.B3PairedStabilizerR44.stabilizer_eq_action_range, `Feit.B3PairedStabilizerR44.full_action_image, `Feit.B3PairedStabilizerR44.preserve_pair, `Feit.B3PairedStabilizerR44.preserve_pair_field, `Feit.B3FaithfulSemidirectR44.complement, `Feit.B3FaithfulSemidirectR44.generator_order, `Feit.B3FaithfulSemidirectR44.centralizer_from_outer, `Feit.B3FaithfulSemidirectR44.extension_restrict, `Feit.B3FaithfulSemidirectR44.extension_field_invariant, `Feit.B3FaithfulSemidirectR44.original_realization, `Feit.B3CliffordFactorKernelR44.scalar_of_two_supports, `Feit.B3CliffordFactorKernelR44.diagonal_sign_kernel] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3PairedStabilizerR44
feit_assert_module_axioms Feit.B3FaithfulSemidirectR44
feit_assert_module_axioms Feit.B3CliffordFactorKernelR44

feit_assert_no_direct_conclusion_hypothesis Feit.B3PairedStabilizerR44.InnerFieldDiagonalNormalForm
feit_report_type Feit.B3PairedStabilizerR44.InnerFieldDiagonalNormalForm
feit_assert_no_direct_conclusion_hypothesis Feit.B3PairedStabilizerR44.stabilizer_eq_action_range
feit_report_type Feit.B3PairedStabilizerR44.stabilizer_eq_action_range
feit_assert_no_direct_conclusion_hypothesis Feit.B3PairedStabilizerR44.full_action_image
feit_report_type Feit.B3PairedStabilizerR44.full_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.B3PairedStabilizerR44.preserve_pair
feit_report_type Feit.B3PairedStabilizerR44.preserve_pair
feit_assert_no_direct_conclusion_hypothesis Feit.B3PairedStabilizerR44.preserve_pair_field
feit_report_type Feit.B3PairedStabilizerR44.preserve_pair_field
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulSemidirectR44.complement
feit_report_type Feit.B3FaithfulSemidirectR44.complement
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulSemidirectR44.generator_order
feit_report_type Feit.B3FaithfulSemidirectR44.generator_order
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulSemidirectR44.centralizer_from_outer
feit_report_type Feit.B3FaithfulSemidirectR44.centralizer_from_outer
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulSemidirectR44.extension_restrict
feit_report_type Feit.B3FaithfulSemidirectR44.extension_restrict
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulSemidirectR44.extension_field_invariant
feit_report_type Feit.B3FaithfulSemidirectR44.extension_field_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulSemidirectR44.original_realization
feit_report_type Feit.B3FaithfulSemidirectR44.original_realization
feit_assert_no_direct_conclusion_hypothesis Feit.B3CliffordFactorKernelR44.scalar_of_two_supports
feit_report_type Feit.B3CliffordFactorKernelR44.scalar_of_two_supports
feit_assert_no_direct_conclusion_hypothesis Feit.B3CliffordFactorKernelR44.diagonal_sign_kernel
feit_report_type Feit.B3CliffordFactorKernelR44.diagonal_sign_kernel

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3PairedStabilizerR44, `Feit.B3FaithfulSemidirectR44, `Feit.B3CliffordFactorKernelR44] do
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
