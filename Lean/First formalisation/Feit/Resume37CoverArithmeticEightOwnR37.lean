import Feit.AxiomGate
import Feit.CoverTwoG24TwelveTwentyFourFieldR36
import Feit.CoverTwoG24SeventhFieldR36
import Feit.DoubleCoverSmallQuadraticFieldsR36
import Feit.DoubleCoverOddLiftR36

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CoverTwoG24TwelveTwentyFourFieldR36.twelve_sup_adjoin_of_sq_neg_six
  unless declaration.toString == "Feit.CoverTwoG24TwelveTwentyFourFieldR36.twelve_sup_adjoin_of_sq_neg_six" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoverTwoG24TwelveTwentyFourFieldR36.imaginary_sqrt_six_join
  unless declaration.toString == "Feit.CoverTwoG24TwelveTwentyFourFieldR36.imaginary_sqrt_six_join" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoverTwoG24SeventhFieldR36.mem_of_sq_neg_seven
  unless declaration.toString == "Feit.CoverTwoG24SeventhFieldR36.mem_of_sq_neg_seven" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CoverTwoG24SeventhFieldR36.adjoin_imaginary_sqrt_seven_le
  unless declaration.toString == "Feit.CoverTwoG24SeventhFieldR36.adjoin_imaginary_sqrt_seven_le" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_two_le_eight
  unless declaration.toString == "Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_two_le_eight" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_two_le_eight
  unless declaration.toString == "Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_two_le_eight" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_three_le_three
  unless declaration.toString == "Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_three_le_three" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.DoubleCoverOddLiftR36.exists_odd_order_lift
  unless declaration.toString == "Feit.DoubleCoverOddLiftR36.exists_odd_order_lift" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.CoverTwoG24TwelveTwentyFourFieldR36, `Feit.CoverTwoG24SeventhFieldR36, `Feit.DoubleCoverSmallQuadraticFieldsR36, `Feit.DoubleCoverOddLiftR36] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24TwelveTwentyFourFieldR36.twelve_sup_adjoin_of_sq_neg_six
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24TwelveTwentyFourFieldR36.imaginary_sqrt_six_join
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24SeventhFieldR36.mem_of_sq_neg_seven
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24SeventhFieldR36.adjoin_imaginary_sqrt_seven_le
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_two_le_eight
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_two_le_eight
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_three_le_three
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOddLiftR36.exists_odd_order_lift
run_cmd do
  let declaration := `Feit.CoverTwoG24TwelveTwentyFourFieldR36.twelve_sup_adjoin_of_sq_neg_six
  unless declaration.toString == "Feit.CoverTwoG24TwelveTwentyFourFieldR36.twelve_sup_adjoin_of_sq_neg_six" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.CoverTwoG24TwelveTwentyFourFieldR36.imaginary_sqrt_six_join
  unless declaration.toString == "Feit.CoverTwoG24TwelveTwentyFourFieldR36.imaginary_sqrt_six_join" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.CoverTwoG24SeventhFieldR36.mem_of_sq_neg_seven
  unless declaration.toString == "Feit.CoverTwoG24SeventhFieldR36.mem_of_sq_neg_seven" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.CoverTwoG24SeventhFieldR36.adjoin_imaginary_sqrt_seven_le
  unless declaration.toString == "Feit.CoverTwoG24SeventhFieldR36.adjoin_imaginary_sqrt_seven_le" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_two_le_eight
  unless declaration.toString == "Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_two_le_eight" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_two_le_eight
  unless declaration.toString == "Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_two_le_eight" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_three_le_three
  unless declaration.toString == "Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_three_le_three" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOddLiftR36.exists_odd_order_lift
  unless declaration.toString == "Feit.DoubleCoverOddLiftR36.exists_odd_order_lift" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
feit_assert_only_standard_axioms Feit.CoverTwoG24TwelveTwentyFourFieldR36.twelve_sup_adjoin_of_sq_neg_six
feit_assert_only_standard_axioms Feit.CoverTwoG24TwelveTwentyFourFieldR36.imaginary_sqrt_six_join
feit_assert_only_standard_axioms Feit.CoverTwoG24SeventhFieldR36.mem_of_sq_neg_seven
feit_assert_only_standard_axioms Feit.CoverTwoG24SeventhFieldR36.adjoin_imaginary_sqrt_seven_le
feit_assert_only_standard_axioms Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_two_le_eight
feit_assert_only_standard_axioms Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_two_le_eight
feit_assert_only_standard_axioms Feit.DoubleCoverSmallQuadraticFieldsR36.adjoin_sq_neg_three_le_three
feit_assert_only_standard_axioms Feit.DoubleCoverOddLiftR36.exists_odd_order_lift
feit_assert_module_axioms Feit.CoverTwoG24TwelveTwentyFourFieldR36
feit_assert_module_axioms Feit.CoverTwoG24SeventhFieldR36
feit_assert_module_axioms Feit.DoubleCoverSmallQuadraticFieldsR36
feit_assert_module_axioms Feit.DoubleCoverOddLiftR36
