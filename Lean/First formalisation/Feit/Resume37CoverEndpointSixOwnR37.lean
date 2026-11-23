import Feit.AxiomGate
import Feit.CoverTwoG24FixedOriginalApplicationR37
import Feit.DoubleCoverPositiveFieldJoinsR37
import Feit.DoubleCoverOuterOriginalR37

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed_at_n
  unless declaration.toString == "Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed_at_n" do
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
  let declaration := `Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed
  unless declaration.toString == "Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed" do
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
  let declaration := `Feit.DoubleCoverPositiveFieldJoinsR37.twelve_sup_adjoin_of_sq_six
  unless declaration.toString == "Feit.DoubleCoverPositiveFieldJoinsR37.twelve_sup_adjoin_of_sq_six" do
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
  let declaration := `Feit.DoubleCoverPositiveFieldJoinsR37.twenty_sup_adjoin_of_sq_ten
  unless declaration.toString == "Feit.DoubleCoverPositiveFieldJoinsR37.twenty_sup_adjoin_of_sq_ten" do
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
  let declaration := `Feit.DoubleCoverPositiveFieldJoinsR37.real_sixteenth_adjoin_le
  unless declaration.toString == "Feit.DoubleCoverPositiveFieldJoinsR37.real_sixteenth_adjoin_le" do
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
  let declaration := `Feit.DoubleCoverOuterOriginalR37.original_outer
  unless declaration.toString == "Feit.DoubleCoverOuterOriginalR37.original_outer" do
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
  for moduleName in #[`Feit.CoverTwoG24FixedOriginalApplicationR37, `Feit.DoubleCoverPositiveFieldJoinsR37, `Feit.DoubleCoverOuterOriginalR37] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed_at_n
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverPositiveFieldJoinsR37.twelve_sup_adjoin_of_sq_six
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverPositiveFieldJoinsR37.twenty_sup_adjoin_of_sq_ten
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverPositiveFieldJoinsR37.real_sixteenth_adjoin_le
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOuterOriginalR37.original_outer
run_cmd do
  let declaration := `Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed_at_n
  unless declaration.toString == "Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed_at_n" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed
  unless declaration.toString == "Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverPositiveFieldJoinsR37.twelve_sup_adjoin_of_sq_six
  unless declaration.toString == "Feit.DoubleCoverPositiveFieldJoinsR37.twelve_sup_adjoin_of_sq_six" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverPositiveFieldJoinsR37.twenty_sup_adjoin_of_sq_ten
  unless declaration.toString == "Feit.DoubleCoverPositiveFieldJoinsR37.twenty_sup_adjoin_of_sq_ten" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverPositiveFieldJoinsR37.real_sixteenth_adjoin_le
  unless declaration.toString == "Feit.DoubleCoverPositiveFieldJoinsR37.real_sixteenth_adjoin_le" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOuterOriginalR37.original_outer
  unless declaration.toString == "Feit.DoubleCoverOuterOriginalR37.original_outer" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
feit_assert_only_standard_axioms Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed_at_n
feit_assert_only_standard_axioms Feit.CoverTwoG24FixedOriginalApplicationR37.original_fixed
feit_assert_only_standard_axioms Feit.DoubleCoverPositiveFieldJoinsR37.twelve_sup_adjoin_of_sq_six
feit_assert_only_standard_axioms Feit.DoubleCoverPositiveFieldJoinsR37.twenty_sup_adjoin_of_sq_ten
feit_assert_only_standard_axioms Feit.DoubleCoverPositiveFieldJoinsR37.real_sixteenth_adjoin_le
feit_assert_only_standard_axioms Feit.DoubleCoverOuterOriginalR37.original_outer
feit_assert_module_axioms Feit.CoverTwoG24FixedOriginalApplicationR37
feit_assert_module_axioms Feit.DoubleCoverPositiveFieldJoinsR37
feit_assert_module_axioms Feit.DoubleCoverOuterOriginalR37
