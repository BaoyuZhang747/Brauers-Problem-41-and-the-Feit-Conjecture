import Feit.AxiomGate
import Feit.F4IsolatedNonsplitFieldR34
import Feit.F4IsolatedJordanAdapterR34
import Feit.F4IsolatedFactorDegreesR34

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.F4IsolatedNonsplitFieldR34.odd_of_power_mod_four
  unless declaration.toString == "Feit.F4IsolatedNonsplitFieldR34.odd_of_power_mod_four" do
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
  let declaration := `Feit.F4IsolatedNonsplitFieldR34.odd_of_nonsplit
  unless declaration.toString == "Feit.F4IsolatedNonsplitFieldR34.odd_of_nonsplit" do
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
  let declaration := `Feit.F4IsolatedNonsplitFieldR34.exists_original_nonsplit_field
  unless declaration.toString == "Feit.F4IsolatedNonsplitFieldR34.exists_original_nonsplit_field" do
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
  let declaration := `Feit.F4IsolatedJordanAdapterR34.order_three_four_power
  unless declaration.toString == "Feit.F4IsolatedJordanAdapterR34.order_three_four_power" do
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
  let declaration := `Feit.F4IsolatedJordanAdapterR34.power_conjugator34
  unless declaration.toString == "Feit.F4IsolatedJordanAdapterR34.power_conjugator34" do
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
  let declaration := `Feit.F4IsolatedJordanAdapterR34.field_le_bot
  unless declaration.toString == "Feit.F4IsolatedJordanAdapterR34.field_le_bot" do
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
  let declaration := `Feit.F4IsolatedJordanAdapterR34.field_invariant
  unless declaration.toString == "Feit.F4IsolatedJordanAdapterR34.field_invariant" do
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
  let declaration := `Feit.F4IsolatedJordanAdapterR34.rational_and_invariant
  unless declaration.toString == "Feit.F4IsolatedJordanAdapterR34.rational_and_invariant" do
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
  let declaration := `Feit.F4IsolatedFactorDegreesR34.unitaryA2Degree_injective
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.unitaryA2Degree_injective" do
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
  let declaration := `Feit.F4IsolatedFactorDegreesR34.unitaryA3Degree_injective
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.unitaryA3Degree_injective" do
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
  let declaration := `Feit.F4IsolatedFactorDegreesR34.a1Degree_injective
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.a1Degree_injective" do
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
  let declaration := `Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees_injective
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees_injective" do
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
  let declaration := `Feit.F4IsolatedFactorDegreesR34.orderFourDegrees_injective
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.orderFourDegrees_injective" do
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
  let declaration := `Feit.F4IsolatedJordanAdapterR34.JordanSource
  unless declaration.toString == "Feit.F4IsolatedJordanAdapterR34.JordanSource" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  match info with
  | .inductInfo _ => pure ()
  | _ => throwError "Expected exact inductive source interface"
  unless (info.value? (allowOpaque := true)).isNone do
    throwError "Inductive interface unexpectedly has a value"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL_TYPE_ONLY {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueAbsent=true"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Inductive source interface type contains sorry"
run_cmd do
  let declaration := `Feit.F4IsolatedFactorDegreesR34.unitaryA2Degree
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.unitaryA2Degree" do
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
  let declaration := `Feit.F4IsolatedFactorDegreesR34.unitaryA3Degree
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.unitaryA3Degree" do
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
  let declaration := `Feit.F4IsolatedFactorDegreesR34.a1Degree
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.a1Degree" do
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
  let declaration := `Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees" do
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
  let declaration := `Feit.F4IsolatedFactorDegreesR34.orderFourDegrees
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.orderFourDegrees" do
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
  for moduleName in #[`Feit.F4IsolatedNonsplitFieldR34, `Feit.F4IsolatedJordanAdapterR34, `Feit.F4IsolatedFactorDegreesR34] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedNonsplitFieldR34.odd_of_power_mod_four
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedNonsplitFieldR34.odd_of_nonsplit
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedNonsplitFieldR34.exists_original_nonsplit_field
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedJordanAdapterR34.order_three_four_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedJordanAdapterR34.power_conjugator34
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedJordanAdapterR34.field_le_bot
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedJordanAdapterR34.field_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedJordanAdapterR34.rational_and_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedFactorDegreesR34.unitaryA2Degree_injective
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedFactorDegreesR34.unitaryA3Degree_injective
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedFactorDegreesR34.a1Degree_injective
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees_injective
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedFactorDegreesR34.orderFourDegrees_injective
run_cmd do
  let declaration := `Feit.F4IsolatedNonsplitFieldR34.exists_original_nonsplit_field
  unless declaration.toString == "Feit.F4IsolatedNonsplitFieldR34.exists_original_nonsplit_field" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4IsolatedJordanAdapterR34.rational_and_invariant
  unless declaration.toString == "Feit.F4IsolatedJordanAdapterR34.rational_and_invariant" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees_injective
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees_injective" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4IsolatedFactorDegreesR34.orderFourDegrees_injective
  unless declaration.toString == "Feit.F4IsolatedFactorDegreesR34.orderFourDegrees_injective" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4IsolatedFactorDegreesR34.unitaryA2Degree"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4IsolatedFactorDegreesR34.unitaryA2Degree
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4IsolatedFactorDegreesR34.unitaryA2Degree"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4IsolatedFactorDegreesR34.unitaryA3Degree"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4IsolatedFactorDegreesR34.unitaryA3Degree
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4IsolatedFactorDegreesR34.unitaryA3Degree"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4IsolatedFactorDegreesR34.a1Degree"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4IsolatedFactorDegreesR34.a1Degree
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4IsolatedFactorDegreesR34.a1Degree"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4IsolatedFactorDegreesR34.orderFourDegrees"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4IsolatedFactorDegreesR34.orderFourDegrees
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4IsolatedFactorDegreesR34.orderFourDegrees"
run_cmd do
  let declaration := `Feit.F4IsolatedJordanAdapterR34.JordanSource.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => ((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.F4IsolatedNonsplitFieldR34.odd_of_power_mod_four
feit_assert_only_standard_axioms Feit.F4IsolatedNonsplitFieldR34.odd_of_nonsplit
feit_assert_only_standard_axioms Feit.F4IsolatedNonsplitFieldR34.exists_original_nonsplit_field
feit_assert_only_standard_axioms Feit.F4IsolatedJordanAdapterR34.order_three_four_power
feit_assert_only_standard_axioms Feit.F4IsolatedJordanAdapterR34.power_conjugator34
feit_assert_only_standard_axioms Feit.F4IsolatedJordanAdapterR34.field_le_bot
feit_assert_only_standard_axioms Feit.F4IsolatedJordanAdapterR34.field_invariant
feit_assert_only_standard_axioms Feit.F4IsolatedJordanAdapterR34.rational_and_invariant
feit_assert_only_standard_axioms Feit.F4IsolatedFactorDegreesR34.unitaryA2Degree_injective
feit_assert_only_standard_axioms Feit.F4IsolatedFactorDegreesR34.unitaryA3Degree_injective
feit_assert_only_standard_axioms Feit.F4IsolatedFactorDegreesR34.a1Degree_injective
feit_assert_only_standard_axioms Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees_injective
feit_assert_only_standard_axioms Feit.F4IsolatedFactorDegreesR34.orderFourDegrees_injective
feit_assert_only_standard_axioms Feit.F4IsolatedJordanAdapterR34.JordanSource
feit_assert_only_standard_axioms Feit.F4IsolatedFactorDegreesR34.unitaryA2Degree
feit_assert_only_standard_axioms Feit.F4IsolatedFactorDegreesR34.unitaryA3Degree
feit_assert_only_standard_axioms Feit.F4IsolatedFactorDegreesR34.a1Degree
feit_assert_only_standard_axioms Feit.F4IsolatedFactorDegreesR34.orderThreeDegrees
feit_assert_only_standard_axioms Feit.F4IsolatedFactorDegreesR34.orderFourDegrees
feit_assert_module_axioms Feit.F4IsolatedNonsplitFieldR34
feit_assert_module_axioms Feit.F4IsolatedJordanAdapterR34
feit_assert_module_axioms Feit.F4IsolatedFactorDegreesR34
