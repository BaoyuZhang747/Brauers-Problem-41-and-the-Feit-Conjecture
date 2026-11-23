import Feit.AxiomGate
import Feit.SameCentreInnerMatchedR35
import Feit.CoverThreeG23CentralR35
import Feit.CoverThreeG23BorelR35

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.SameCentreInnerMatchedR35.central_of_trace
  unless declaration.toString == "Feit.SameCentreInnerMatchedR35.central_of_trace" do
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
  let declaration := `Feit.SameCentreInnerMatchedR35.realization_lower
  unless declaration.toString == "Feit.SameCentreInnerMatchedR35.realization_lower" do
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
  let declaration := `Feit.SameCentreInnerMatchedR35.realization_alpha_field
  unless declaration.toString == "Feit.SameCentreInnerMatchedR35.realization_alpha_field" do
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
  let declaration := `Feit.CoverThreeG23CentralR35.central_faithful
  unless declaration.toString == "Feit.CoverThreeG23CentralR35.central_faithful" do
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
  let declaration := `Feit.CoverThreeG23CentralR35.stabilizer_eq_inner
  unless declaration.toString == "Feit.CoverThreeG23CentralR35.stabilizer_eq_inner" do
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
  let declaration := `Feit.CoverThreeG23CentralR35.proper_of_card_lt
  unless declaration.toString == "Feit.CoverThreeG23CentralR35.proper_of_card_lt" do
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
  let declaration := `Feit.CoverThreeG23CentralR35.central_line_field
  unless declaration.toString == "Feit.CoverThreeG23CentralR35.central_line_field" do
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
  let declaration := `Feit.CoverThreeG23CentralR35.original_non189
  unless declaration.toString == "Feit.CoverThreeG23CentralR35.original_non189" do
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
  let declaration := `Feit.CoverThreeG23BorelR35.period_value_field
  unless declaration.toString == "Feit.CoverThreeG23BorelR35.period_value_field" do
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
  let declaration := `Feit.CoverThreeG23BorelR35.exists_product
  unless declaration.toString == "Feit.CoverThreeG23BorelR35.exists_product" do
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
  let declaration := `Feit.CoverThreeG23BorelR35.original_189
  unless declaration.toString == "Feit.CoverThreeG23BorelR35.original_189" do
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
  let declaration := `Feit.SameCentreInnerMatchedR35.centerIn
  unless declaration.toString == "Feit.SameCentreInnerMatchedR35.centerIn" do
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
  let declaration := `Feit.SameCentreInnerMatchedR35.realization
  unless declaration.toString == "Feit.SameCentreInnerMatchedR35.realization" do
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
  for moduleName in #[`Feit.SameCentreInnerMatchedR35, `Feit.CoverThreeG23CentralR35, `Feit.CoverThreeG23BorelR35] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.SameCentreInnerMatchedR35.central_of_trace
feit_assert_no_direct_conclusion_hypothesis Feit.SameCentreInnerMatchedR35.realization_lower
feit_assert_no_direct_conclusion_hypothesis Feit.SameCentreInnerMatchedR35.realization_alpha_field
feit_assert_no_direct_conclusion_hypothesis Feit.CoverThreeG23CentralR35.central_faithful
feit_assert_no_direct_conclusion_hypothesis Feit.CoverThreeG23CentralR35.stabilizer_eq_inner
feit_assert_no_direct_conclusion_hypothesis Feit.CoverThreeG23CentralR35.proper_of_card_lt
feit_assert_no_direct_conclusion_hypothesis Feit.CoverThreeG23CentralR35.central_line_field
feit_assert_no_direct_conclusion_hypothesis Feit.CoverThreeG23CentralR35.original_non189
feit_assert_no_direct_conclusion_hypothesis Feit.CoverThreeG23BorelR35.period_value_field
feit_assert_no_direct_conclusion_hypothesis Feit.CoverThreeG23BorelR35.exists_product
feit_assert_no_direct_conclusion_hypothesis Feit.CoverThreeG23BorelR35.original_189
run_cmd do
  let declaration := `Feit.SameCentreInnerMatchedR35.realization
  unless declaration.toString == "Feit.SameCentreInnerMatchedR35.realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SameCentreInnerMatchedR35.realization_lower
  unless declaration.toString == "Feit.SameCentreInnerMatchedR35.realization_lower" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SameCentreInnerMatchedR35.realization_alpha_field
  unless declaration.toString == "Feit.SameCentreInnerMatchedR35.realization_alpha_field" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.CoverThreeG23CentralR35.stabilizer_eq_inner
  unless declaration.toString == "Feit.CoverThreeG23CentralR35.stabilizer_eq_inner" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.CoverThreeG23CentralR35.original_non189
  unless declaration.toString == "Feit.CoverThreeG23CentralR35.original_non189" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.CoverThreeG23BorelR35.original_189
  unless declaration.toString == "Feit.CoverThreeG23BorelR35.original_189" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SameCentreInnerMatchedR35.centerIn"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SameCentreInnerMatchedR35.centerIn
run_cmd do
  logInfo "FEIT_BODY_END Feit.SameCentreInnerMatchedR35.centerIn"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SameCentreInnerMatchedR35.realization"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SameCentreInnerMatchedR35.realization
run_cmd do
  logInfo "FEIT_BODY_END Feit.SameCentreInnerMatchedR35.realization"
feit_assert_only_standard_axioms Feit.SameCentreInnerMatchedR35.central_of_trace
feit_assert_only_standard_axioms Feit.SameCentreInnerMatchedR35.realization_lower
feit_assert_only_standard_axioms Feit.SameCentreInnerMatchedR35.realization_alpha_field
feit_assert_only_standard_axioms Feit.CoverThreeG23CentralR35.central_faithful
feit_assert_only_standard_axioms Feit.CoverThreeG23CentralR35.stabilizer_eq_inner
feit_assert_only_standard_axioms Feit.CoverThreeG23CentralR35.proper_of_card_lt
feit_assert_only_standard_axioms Feit.CoverThreeG23CentralR35.central_line_field
feit_assert_only_standard_axioms Feit.CoverThreeG23CentralR35.original_non189
feit_assert_only_standard_axioms Feit.CoverThreeG23BorelR35.period_value_field
feit_assert_only_standard_axioms Feit.CoverThreeG23BorelR35.exists_product
feit_assert_only_standard_axioms Feit.CoverThreeG23BorelR35.original_189
feit_assert_only_standard_axioms Feit.SameCentreInnerMatchedR35.centerIn
feit_assert_only_standard_axioms Feit.SameCentreInnerMatchedR35.realization
feit_assert_module_axioms Feit.SameCentreInnerMatchedR35
feit_assert_module_axioms Feit.CoverThreeG23CentralR35
feit_assert_module_axioms Feit.CoverThreeG23BorelR35
