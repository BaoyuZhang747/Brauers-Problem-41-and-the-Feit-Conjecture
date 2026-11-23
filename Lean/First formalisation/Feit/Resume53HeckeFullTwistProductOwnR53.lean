import Feit.AxiomGate
import Feit.HeckeFullTwistProductR53

/-! First new-only stored-expression and focused semantic audit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.HeckeFullTwistProductR53.asc,
      `Feit.HeckeFullTwistProductR53.desc,
      `Feit.HeckeFullTwistProductR53.longestWord,
      `Feit.HeckeFullTwistProductR53.asc_succ,
      `Feit.HeckeFullTwistProductR53.desc_succ,
      `Feit.HeckeFullTwistProductR53.murphyWord_desc_asc,
      `Feit.HeckeFullTwistProductR53.commute_asc,
      `Feit.HeckeFullTwistProductR53.commute_longest,
      `Feit.HeckeFullTwistProductR53.longest_square_product,
      `Feit.HeckeFullTwistProductR53.longest_square_product_of_generator_commute] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HeckeFullTwistProductR53
#print Feit.HeckeFullTwistProductR53.asc
#print Feit.HeckeFullTwistProductR53.desc
#print Feit.HeckeFullTwistProductR53.longestWord
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistProductR53.asc_succ
feit_report_type Feit.HeckeFullTwistProductR53.asc_succ
#print Feit.HeckeFullTwistProductR53.asc_succ
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistProductR53.desc_succ
feit_report_type Feit.HeckeFullTwistProductR53.desc_succ
#print Feit.HeckeFullTwistProductR53.desc_succ
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistProductR53.murphyWord_desc_asc
feit_report_type Feit.HeckeFullTwistProductR53.murphyWord_desc_asc
#print Feit.HeckeFullTwistProductR53.murphyWord_desc_asc
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistProductR53.commute_asc
feit_report_type Feit.HeckeFullTwistProductR53.commute_asc
#print Feit.HeckeFullTwistProductR53.commute_asc
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistProductR53.commute_longest
feit_report_type Feit.HeckeFullTwistProductR53.commute_longest
#print Feit.HeckeFullTwistProductR53.commute_longest
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistProductR53.longest_square_product
feit_report_type Feit.HeckeFullTwistProductR53.longest_square_product
#print Feit.HeckeFullTwistProductR53.longest_square_product
feit_assert_no_direct_conclusion_hypothesis Feit.HeckeFullTwistProductR53.longest_square_product_of_generator_commute
feit_report_type Feit.HeckeFullTwistProductR53.longest_square_product_of_generator_commute
#print Feit.HeckeFullTwistProductR53.longest_square_product_of_generator_commute

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HeckeFullTwistProductR53] do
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
