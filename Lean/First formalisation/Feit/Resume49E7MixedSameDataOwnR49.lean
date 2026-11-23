import Feit.AxiomGate
import Feit.E7MixedOriginalLowerPackageR49
import Feit.E7MixedSameDataMatchedR49
import Feit.E7MixedOriginalReturnQuotientR49

/-! New-only audit of the same lower construction and its finite-cover
composition. All original carrier/source instantiations remain explicit.
The limited direct-hypothesis check does not replace the source review. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedOriginalLowerPackageR49.exists_same_lower_package,
      `Feit.E7MixedSameDataMatchedR49.same_data_finite_cover_matched,
      `Feit.E7MixedOriginalReturnQuotientR49.quotient_generator_period,
      `Feit.E7MixedOriginalReturnQuotientR49.returnQuotient,
      `Feit.E7MixedOriginalReturnQuotientR49.returnQuotient_value,
      `Feit.E7MixedOriginalReturnQuotientR49.returnQuotient_base,
      `Feit.E7MixedOriginalReturnQuotientR49.returnQuotient_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedOriginalLowerPackageR49
feit_assert_module_axioms Feit.E7MixedSameDataMatchedR49
feit_assert_module_axioms Feit.E7MixedOriginalReturnQuotientR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLowerPackageR49.exists_same_lower_package
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedSameDataMatchedR49.same_data_finite_cover_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalReturnQuotientR49.quotient_generator_period
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalReturnQuotientR49.returnQuotient_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalReturnQuotientR49.returnQuotient_base
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalReturnQuotientR49.returnQuotient_field
feit_report_type Feit.E7MixedOriginalLowerPackageR49.exists_same_lower_package
feit_report_type Feit.E7MixedSameDataMatchedR49.same_data_finite_cover_matched
feit_report_type Feit.E7MixedOriginalReturnQuotientR49.returnQuotient_field

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedOriginalLowerPackageR49, `Feit.E7MixedSameDataMatchedR49,
      `Feit.E7MixedOriginalReturnQuotientR49] do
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
