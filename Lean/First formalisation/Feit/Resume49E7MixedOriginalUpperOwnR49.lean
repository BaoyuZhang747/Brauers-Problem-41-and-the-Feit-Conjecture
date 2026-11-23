import Feit.AxiomGate
import Feit.E7MixedOriginalUpperR49
import Feit.E7MixedSameCoefficientSpaceR49

/-! First new-only audit of original mixed covariance, upper connection and
common coefficient space. Earlier scalar/cocycle/upper-algebra audits are
reused. Source and full matched-return obligations remain explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalCovarianceR49.original_prescribed_twisted_covariance,
      `Feit.E7MixedOriginalCovarianceR49.original_prescribed_period,
      `Feit.E7MixedOriginalUpperR49.original_diagonal_invariant,
      `Feit.E7MixedOriginalUpperR49.original_diagonal_square,
      `Feit.E7MixedOriginalUpperR49.exists_original_upper,
      `Feit.E7MixedSameCoefficientSpaceR49.exists_same_coefficient_space] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalCovarianceR49
feit_assert_module_axioms Feit.E7MixedOriginalUpperR49
feit_assert_module_axioms Feit.E7MixedSameCoefficientSpaceR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalCovarianceR49.original_prescribed_twisted_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalUpperR49.exists_original_upper
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedSameCoefficientSpaceR49.exists_same_coefficient_space
feit_report_type Feit.E7MixedOriginalCovarianceR49.original_prescribed_twisted_covariance
feit_report_type Feit.E7MixedOriginalCovarianceR49.original_prescribed_period
feit_report_type Feit.E7MixedOriginalUpperR49.original_diagonal_invariant
feit_report_type Feit.E7MixedOriginalUpperR49.original_diagonal_square
feit_report_type Feit.E7MixedOriginalUpperR49.exists_original_upper
feit_report_type Feit.E7MixedSameCoefficientSpaceR49.exists_same_coefficient_space
#print Feit.E7MixedOriginalUpperR49.exists_original_upper
#print Feit.E7MixedSameCoefficientSpaceR49.exists_same_coefficient_space

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalCovarianceR49, `Feit.E7MixedOriginalUpperR49, `Feit.E7MixedSameCoefficientSpaceR49] do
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
