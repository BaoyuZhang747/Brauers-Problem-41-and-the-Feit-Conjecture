import Feit.AxiomGate
import Feit.D4TwoFixedCentralCharactersR54

/-! First new-only raw-case application audit. Retained endpoints are reused. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.D4TwoFixedCentralCharactersR54.quotientMap_inl,
      `Feit.D4TwoFixedCentralCharactersR54.quotientMap_inr,
      `Feit.D4TwoFixedCentralCharactersR54.quotientMap_surjective,
      `Feit.D4TwoFixedCentralCharactersR54.exists_original_characters] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.D4TwoFixedCentralCharactersR54
feit_assert_no_direct_conclusion_hypothesis Feit.D4TwoFixedCentralCharactersR54.quotientMap_inl
feit_report_type Feit.D4TwoFixedCentralCharactersR54.quotientMap_inl
#print Feit.D4TwoFixedCentralCharactersR54.quotientMap_inl

feit_assert_no_direct_conclusion_hypothesis Feit.D4TwoFixedCentralCharactersR54.quotientMap_inr
feit_report_type Feit.D4TwoFixedCentralCharactersR54.quotientMap_inr
#print Feit.D4TwoFixedCentralCharactersR54.quotientMap_inr

feit_assert_no_direct_conclusion_hypothesis Feit.D4TwoFixedCentralCharactersR54.quotientMap_surjective
feit_report_type Feit.D4TwoFixedCentralCharactersR54.quotientMap_surjective
#print Feit.D4TwoFixedCentralCharactersR54.quotientMap_surjective

feit_assert_no_direct_conclusion_hypothesis Feit.D4TwoFixedCentralCharactersR54.exists_original_characters
feit_report_type Feit.D4TwoFixedCentralCharactersR54.exists_original_characters
#print Feit.D4TwoFixedCentralCharactersR54.exists_original_characters

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.D4TwoFixedCentralCharactersR54
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    if let some value := info.value? (allowOpaque := true) then
      unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
        throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
