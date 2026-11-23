import Feit.AxiomGate
import Feit.E7IsolatedJordanTransportR36
import Feit.E7IsolatedOddOriginalR36
import Feit.E7IsolatedPartitionCensusR36

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.E7IsolatedJordanTransportR36.uniform_label_fixed
  unless declaration.toString == "Feit.E7IsolatedJordanTransportR36.uniform_label_fixed" do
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
  let declaration := `Feit.E7IsolatedJordanTransportR36.rational_and_field_invariant
  unless declaration.toString == "Feit.E7IsolatedJordanTransportR36.rational_and_field_invariant" do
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
  let declaration := `Feit.E7IsolatedOddOriginalR36.two_pow_odd_mod_three
  unless declaration.toString == "Feit.E7IsolatedOddOriginalR36.two_pow_odd_mod_three" do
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
  let declaration := `Feit.E7IsolatedOddOriginalR36.exists_original_odd
  unless declaration.toString == "Feit.E7IsolatedOddOriginalR36.exists_original_odd" do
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
  let declaration := `Feit.E7IsolatedPartitionCensusR36.partition_six_card
  unless declaration.toString == "Feit.E7IsolatedPartitionCensusR36.partition_six_card" do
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
  let declaration := `Feit.E7IsolatedPartitionCensusR36.partition_three_card
  unless declaration.toString == "Feit.E7IsolatedPartitionCensusR36.partition_three_card" do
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
  let declaration := `Feit.E7IsolatedPartitionCensusR36.partition_pair_card
  unless declaration.toString == "Feit.E7IsolatedPartitionCensusR36.partition_pair_card" do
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
  let declaration := `Feit.E7IsolatedPartitionCensusR36.series_card
  unless declaration.toString == "Feit.E7IsolatedPartitionCensusR36.series_card" do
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
  for moduleName in #[`Feit.E7IsolatedJordanTransportR36, `Feit.E7IsolatedOddOriginalR36, `Feit.E7IsolatedPartitionCensusR36] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.E7IsolatedJordanTransportR36.uniform_label_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7IsolatedJordanTransportR36.rational_and_field_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.E7IsolatedOddOriginalR36.two_pow_odd_mod_three
feit_assert_no_direct_conclusion_hypothesis Feit.E7IsolatedOddOriginalR36.exists_original_odd
feit_assert_no_direct_conclusion_hypothesis Feit.E7IsolatedPartitionCensusR36.partition_six_card
feit_assert_no_direct_conclusion_hypothesis Feit.E7IsolatedPartitionCensusR36.partition_three_card
feit_assert_no_direct_conclusion_hypothesis Feit.E7IsolatedPartitionCensusR36.partition_pair_card
feit_assert_no_direct_conclusion_hypothesis Feit.E7IsolatedPartitionCensusR36.series_card
run_cmd do
  let declaration := `Feit.E7IsolatedJordanTransportR36.uniform_label_fixed
  unless declaration.toString == "Feit.E7IsolatedJordanTransportR36.uniform_label_fixed" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7IsolatedJordanTransportR36.rational_and_field_invariant
  unless declaration.toString == "Feit.E7IsolatedJordanTransportR36.rational_and_field_invariant" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7IsolatedOddOriginalR36.exists_original_odd
  unless declaration.toString == "Feit.E7IsolatedOddOriginalR36.exists_original_odd" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7IsolatedPartitionCensusR36.series_card
  unless declaration.toString == "Feit.E7IsolatedPartitionCensusR36.series_card" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
feit_assert_only_standard_axioms Feit.E7IsolatedJordanTransportR36.uniform_label_fixed
feit_assert_only_standard_axioms Feit.E7IsolatedJordanTransportR36.rational_and_field_invariant
feit_assert_only_standard_axioms Feit.E7IsolatedOddOriginalR36.two_pow_odd_mod_three
feit_assert_only_standard_axioms Feit.E7IsolatedOddOriginalR36.exists_original_odd
feit_assert_only_standard_axioms Feit.E7IsolatedPartitionCensusR36.partition_six_card
feit_assert_only_standard_axioms Feit.E7IsolatedPartitionCensusR36.partition_three_card
feit_assert_only_standard_axioms Feit.E7IsolatedPartitionCensusR36.partition_pair_card
feit_assert_only_standard_axioms Feit.E7IsolatedPartitionCensusR36.series_card
feit_assert_module_axioms Feit.E7IsolatedJordanTransportR36
feit_assert_module_axioms Feit.E7IsolatedOddOriginalR36
feit_assert_module_axioms Feit.E7IsolatedPartitionCensusR36
