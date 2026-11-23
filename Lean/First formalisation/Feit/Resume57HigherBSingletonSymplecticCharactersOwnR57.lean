import Feit.AxiomGate
import Feit.HigherBSingletonSymplecticCharactersR57

/-! First new-only audit of the same symplectic centralizer product characters and factor coefficient action.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonSymplecticCharactersR57.factorField,
      `Feit.HigherBSingletonSymplecticCharactersR57.factorField_matrix,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerProduct,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerEquiv_field,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_apply,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_eq_iff,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_rational,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_field] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonSymplecticCharactersR57
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticCharactersR57.factorField_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticCharactersR57.centralizerEquiv_field
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_apply
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_eq_iff
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_rational
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_field
feit_report_type Feit.HigherBSingletonSymplecticCharactersR57.factorField
#print Feit.HigherBSingletonSymplecticCharactersR57.factorField
feit_report_type Feit.HigherBSingletonSymplecticCharactersR57.factorField_matrix
#print Feit.HigherBSingletonSymplecticCharactersR57.factorField_matrix
feit_report_type Feit.HigherBSingletonSymplecticCharactersR57.centralizerProduct
#print Feit.HigherBSingletonSymplecticCharactersR57.centralizerProduct
feit_report_type Feit.HigherBSingletonSymplecticCharactersR57.centralizerEquiv_field
#print Feit.HigherBSingletonSymplecticCharactersR57.centralizerEquiv_field
feit_report_type Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter
#print Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter
feit_report_type Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_apply
#print Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_apply
feit_report_type Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_eq_iff
#print Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_eq_iff
feit_report_type Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_rational
#print Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_rational
feit_report_type Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_field
#print Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_field

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonSymplecticCharactersR57.factorField,
      `Feit.HigherBSingletonSymplecticCharactersR57.factorField_matrix,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerProduct,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerEquiv_field,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_apply,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_eq_iff,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_rational,
      `Feit.HigherBSingletonSymplecticCharactersR57.centralizerCharacter_field] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonSymplecticCharactersR57] do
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

