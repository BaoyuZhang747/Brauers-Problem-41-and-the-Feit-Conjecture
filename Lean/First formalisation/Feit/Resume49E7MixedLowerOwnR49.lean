import Feit.AxiomGate
import Feit.E7MixedLowerCoverBaseR49
import Feit.E7MixedLowerCoverCyclicR49
import Feit.E7MixedLowerProjectiveLineR49
import Feit.E7MixedLowerCocycleValuesR49
import Feit.E7MixedLowerTwistR49
import Feit.E7MixedOriginalLowerLineR49
import Feit.E7MixedOriginalBaseLineR49

/-! New-only serialized checks for the seven mixed E7 lower-construction
modules. Original group dictionaries/source applicability remain explicit.
This audit proves neither their inhabitation nor a whole matched conclusion.
Bounded printer elisions are distinct from serialized placeholders. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedLowerCoverBaseR49.baseNormal,
      `Feit.E7MixedLowerCoverBaseR49.baseLine,
      `Feit.E7MixedLowerCoverBaseR49.lifted_conjugation,
      `Feit.E7MixedLowerCoverBaseR49.baseLine_invariant,
      `Feit.E7MixedLowerCoverBaseR49.lift_pow,
      `Feit.E7MixedLowerCoverCyclicR49.quotient_order,
      `Feit.E7MixedLowerCoverCyclicR49.quotient_generator,
      `Feit.E7MixedLowerCoverCyclicR49.exists_cover_line,
      `Feit.E7MixedLowerProjectiveLineR49.lift_mul,
      `Feit.E7MixedLowerProjectiveLineR49.exists_original_projective_line,
      `Feit.E7MixedLowerCocycleValuesR49.originalSign,
      `Feit.E7MixedLowerCocycleValuesR49.left_base,
      `Feit.E7MixedLowerCocycleValuesR49.left_generator,
      `Feit.E7MixedLowerCocycleValuesR49.sign_generator,
      `Feit.E7MixedLowerCocycleValuesR49.right_generator,
      `Feit.E7MixedLowerCocycleValuesR49.sign_square,
      `Feit.E7MixedLowerTwistR49.original_twist,
      `Feit.E7MixedOriginalLowerLineR49.exists_original_lower_line,
      `Feit.E7MixedOriginalLowerLineR49.original_monomial_value,
      `Feit.E7MixedOriginalBaseLineR49.exists_original_base_line] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedLowerCoverBaseR49
feit_assert_module_axioms Feit.E7MixedLowerCoverCyclicR49
feit_assert_module_axioms Feit.E7MixedLowerProjectiveLineR49
feit_assert_module_axioms Feit.E7MixedLowerCocycleValuesR49
feit_assert_module_axioms Feit.E7MixedLowerTwistR49
feit_assert_module_axioms Feit.E7MixedOriginalLowerLineR49
feit_assert_module_axioms Feit.E7MixedOriginalBaseLineR49

feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedLowerCoverBaseR49.lifted_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedLowerCoverBaseR49.baseLine_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedLowerCoverCyclicR49.exists_cover_line
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedLowerProjectiveLineR49.exists_original_projective_line
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedLowerTwistR49.original_twist
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLowerLineR49.exists_original_lower_line
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalLowerLineR49.original_monomial_value
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedOriginalBaseLineR49.exists_original_base_line

feit_report_type Feit.E7MixedLowerTwistR49.original_twist
feit_report_type Feit.E7MixedOriginalLowerLineR49.exists_original_lower_line
feit_report_type Feit.E7MixedOriginalLowerLineR49.original_monomial_value
feit_report_type Feit.E7MixedOriginalBaseLineR49.exists_original_base_line

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedLowerCoverBaseR49, `Feit.E7MixedLowerCoverCyclicR49, `Feit.E7MixedLowerProjectiveLineR49, `Feit.E7MixedLowerCocycleValuesR49, `Feit.E7MixedLowerTwistR49, `Feit.E7MixedOriginalLowerLineR49, `Feit.E7MixedOriginalBaseLineR49] do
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
