import Feit.AxiomGate
import Feit.CentralInflationTransportR34

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CentralInflationTransportR34.pullback_closureValue
  unless declaration.toString == "Feit.CentralInflationTransportR34.pullback_closureValue" do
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
  let declaration := `Feit.CentralInflationTransportR34.pullback_return
  unless declaration.toString == "Feit.CentralInflationTransportR34.pullback_return" do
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
  let declaration := `Feit.CentralInflationTransportR34.finiteB
  unless declaration.toString == "Feit.CentralInflationTransportR34.finiteB" do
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
  let declaration := `Feit.CentralInflationTransportR34.innerEquiv_coe
  unless declaration.toString == "Feit.CentralInflationTransportR34.innerEquiv_coe" do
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
  let declaration := `Feit.CentralInflationTransportR34.innerEquiv_symm_coe
  unless declaration.toString == "Feit.CentralInflationTransportR34.innerEquiv_symm_coe" do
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
  let declaration := `Feit.CentralInflationTransportR34.intersectionEquiv_coe
  unless declaration.toString == "Feit.CentralInflationTransportR34.intersectionEquiv_coe" do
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
  let declaration := `Feit.CentralInflationTransportR34.intersectionEquiv_symm_coe
  unless declaration.toString == "Feit.CentralInflationTransportR34.intersectionEquiv_symm_coe" do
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
  let declaration := `Feit.CentralInflationTransportR34.quotientEquiv_symm_mk
  unless declaration.toString == "Feit.CentralInflationTransportR34.quotientEquiv_symm_mk" do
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
  let declaration := `Feit.CentralInflationTransportR34.transported_upper_irreducible
  unless declaration.toString == "Feit.CentralInflationTransportR34.transported_upper_irreducible" do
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
  let declaration := `Feit.CentralInflationTransportR34.transported_lower_irreducible
  unless declaration.toString == "Feit.CentralInflationTransportR34.transported_lower_irreducible" do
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
  let declaration := `Feit.CentralInflationTransportR34.transported_lower_field
  unless declaration.toString == "Feit.CentralInflationTransportR34.transported_lower_field" do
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
  let declaration := `Feit.CentralInflationTransportR34.exists_original_realization
  unless declaration.toString == "Feit.CentralInflationTransportR34.exists_original_realization" do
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
  let declaration := `Feit.CentralInflationTransportR34.transportedLower
  unless declaration.toString == "Feit.CentralInflationTransportR34.transportedLower" do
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
  let declaration := `Feit.CentralInflationTransportR34.innerEquiv
  unless declaration.toString == "Feit.CentralInflationTransportR34.innerEquiv" do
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
  let declaration := `Feit.CentralInflationTransportR34.intersectionEquiv
  unless declaration.toString == "Feit.CentralInflationTransportR34.intersectionEquiv" do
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
  let declaration := `Feit.CentralInflationTransportR34.quotientEquiv
  unless declaration.toString == "Feit.CentralInflationTransportR34.quotientEquiv" do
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
  let declaration := `Feit.CentralInflationTransportR34.originalLower
  unless declaration.toString == "Feit.CentralInflationTransportR34.originalLower" do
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
  for moduleName in #[`Feit.CentralInflationTransportR34] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.pullback_closureValue
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.pullback_return
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.finiteB
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.innerEquiv_coe
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.innerEquiv_symm_coe
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.intersectionEquiv_coe
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.intersectionEquiv_symm_coe
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.quotientEquiv_symm_mk
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.transported_upper_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.transported_lower_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.transported_lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.CentralInflationTransportR34.exists_original_realization
run_cmd do
  let declaration := `Feit.CentralInflationTransportR34.finiteB
  unless declaration.toString == "Feit.CentralInflationTransportR34.finiteB" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.CentralInflationTransportR34.exists_original_realization
  unless declaration.toString == "Feit.CentralInflationTransportR34.exists_original_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CentralInflationTransportR34.transportedLower"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.CentralInflationTransportR34.transportedLower
run_cmd do
  logInfo "FEIT_BODY_END Feit.CentralInflationTransportR34.transportedLower"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CentralInflationTransportR34.innerEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.CentralInflationTransportR34.innerEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.CentralInflationTransportR34.innerEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CentralInflationTransportR34.intersectionEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.CentralInflationTransportR34.intersectionEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.CentralInflationTransportR34.intersectionEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CentralInflationTransportR34.quotientEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.CentralInflationTransportR34.quotientEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.CentralInflationTransportR34.quotientEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CentralInflationTransportR34.originalLower"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.CentralInflationTransportR34.originalLower
run_cmd do
  logInfo "FEIT_BODY_END Feit.CentralInflationTransportR34.originalLower"
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.pullback_closureValue
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.pullback_return
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.finiteB
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.innerEquiv_coe
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.innerEquiv_symm_coe
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.intersectionEquiv_coe
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.intersectionEquiv_symm_coe
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.quotientEquiv_symm_mk
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.transported_upper_irreducible
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.transported_lower_irreducible
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.transported_lower_field
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.exists_original_realization
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.transportedLower
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.innerEquiv
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.intersectionEquiv
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.quotientEquiv
feit_assert_only_standard_axioms Feit.CentralInflationTransportR34.originalLower
feit_assert_module_axioms Feit.CentralInflationTransportR34
