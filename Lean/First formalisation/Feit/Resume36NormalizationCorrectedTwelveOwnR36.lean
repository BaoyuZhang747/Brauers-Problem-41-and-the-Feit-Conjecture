import Feit.AxiomGate
import Feit.SourceOrbitExactNormalizationR36
import Feit.SourceNoGraphCorrectedActionDataR36

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceOrbitExactNormalizationR36 `Feit.SourceOrbitExactNormalizationR36.lower_return
  unless declaration.toString == "_private.Feit.SourceOrbitExactNormalizationR36.0.Feit.SourceOrbitExactNormalizationR36.lower_return" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceOrbitExactNormalizationR36 `Feit.SourceOrbitExactNormalizationR36.Linear.original_inner
  unless declaration.toString == "_private.Feit.SourceOrbitExactNormalizationR36.0.Feit.SourceOrbitExactNormalizationR36.Linear.original_inner" do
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
  let declaration := `Feit.SourceOrbitExactNormalizationR36.Linear.exists_same_word_normalization
  unless declaration.toString == "Feit.SourceOrbitExactNormalizationR36.Linear.exists_same_word_normalization" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceOrbitExactNormalizationR36 `Feit.SourceOrbitExactNormalizationR36.Unitary.original_inner
  unless declaration.toString == "_private.Feit.SourceOrbitExactNormalizationR36.0.Feit.SourceOrbitExactNormalizationR36.Unitary.original_inner" do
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
  let declaration := `Feit.SourceOrbitExactNormalizationR36.Unitary.exists_same_word_normalization
  unless declaration.toString == "Feit.SourceOrbitExactNormalizationR36.Unitary.exists_same_word_normalization" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphCorrectedActionDataR36 `Feit.SourceNoGraphCorrectedActionDataR36.corrected_quotient
  unless declaration.toString == "_private.Feit.SourceNoGraphCorrectedActionDataR36.0.Feit.SourceNoGraphCorrectedActionDataR36.corrected_quotient" do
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
  let declaration := `Feit.SourceNoGraphCorrectedActionDataR36.Linear.exists_corrected_action_data
  unless declaration.toString == "Feit.SourceNoGraphCorrectedActionDataR36.Linear.exists_corrected_action_data" do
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
  let declaration := `Feit.SourceNoGraphCorrectedActionDataR36.Unitary.exists_corrected_action_data
  unless declaration.toString == "Feit.SourceNoGraphCorrectedActionDataR36.Unitary.exists_corrected_action_data" do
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
  let declaration := `Feit.SourceOrbitExactNormalizationR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceOrbitExactNormalizationR36.Linear.torusFintype" do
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
  let declaration := `Feit.SourceOrbitExactNormalizationR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceOrbitExactNormalizationR36.Unitary.torusFintype" do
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
  let declaration := `Feit.SourceNoGraphCorrectedActionDataR36.Linear.torusFintype
  unless declaration.toString == "Feit.SourceNoGraphCorrectedActionDataR36.Linear.torusFintype" do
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
  let declaration := `Feit.SourceNoGraphCorrectedActionDataR36.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceNoGraphCorrectedActionDataR36.Unitary.torusFintype" do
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
  for moduleName in #[`Feit.SourceOrbitExactNormalizationR36, `Feit.SourceNoGraphCorrectedActionDataR36] do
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
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceOrbitExactNormalizationR36 `Feit.SourceOrbitExactNormalizationR36.lower_return
  unless declaration.toString == "_private.Feit.SourceOrbitExactNormalizationR36.0.Feit.SourceOrbitExactNormalizationR36.lower_return" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceOrbitExactNormalizationR36 `Feit.SourceOrbitExactNormalizationR36.Linear.original_inner
  unless declaration.toString == "_private.Feit.SourceOrbitExactNormalizationR36.0.Feit.SourceOrbitExactNormalizationR36.Linear.original_inner" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourceOrbitExactNormalizationR36.Linear.exists_same_word_normalization
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceOrbitExactNormalizationR36 `Feit.SourceOrbitExactNormalizationR36.Unitary.original_inner
  unless declaration.toString == "_private.Feit.SourceOrbitExactNormalizationR36.0.Feit.SourceOrbitExactNormalizationR36.Unitary.original_inner" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourceOrbitExactNormalizationR36.Unitary.exists_same_word_normalization
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphCorrectedActionDataR36 `Feit.SourceNoGraphCorrectedActionDataR36.corrected_quotient
  unless declaration.toString == "_private.Feit.SourceNoGraphCorrectedActionDataR36.0.Feit.SourceNoGraphCorrectedActionDataR36.corrected_quotient" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphCorrectedActionDataR36.Linear.exists_corrected_action_data
feit_assert_no_direct_conclusion_hypothesis Feit.SourceNoGraphCorrectedActionDataR36.Unitary.exists_corrected_action_data
run_cmd do
  let declaration := `Feit.SourceOrbitExactNormalizationR36.Linear.exists_same_word_normalization
  unless declaration.toString == "Feit.SourceOrbitExactNormalizationR36.Linear.exists_same_word_normalization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceOrbitExactNormalizationR36.Unitary.exists_same_word_normalization
  unless declaration.toString == "Feit.SourceOrbitExactNormalizationR36.Unitary.exists_same_word_normalization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceNoGraphCorrectedActionDataR36.Linear.exists_corrected_action_data
  unless declaration.toString == "Feit.SourceNoGraphCorrectedActionDataR36.Linear.exists_corrected_action_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceNoGraphCorrectedActionDataR36.Unitary.exists_corrected_action_data
  unless declaration.toString == "Feit.SourceNoGraphCorrectedActionDataR36.Unitary.exists_corrected_action_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceOrbitExactNormalizationR36.Linear.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceOrbitExactNormalizationR36.Linear.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceOrbitExactNormalizationR36.Linear.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceOrbitExactNormalizationR36.Unitary.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceOrbitExactNormalizationR36.Unitary.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceOrbitExactNormalizationR36.Unitary.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphCorrectedActionDataR36.Linear.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphCorrectedActionDataR36.Linear.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphCorrectedActionDataR36.Linear.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceNoGraphCorrectedActionDataR36.Unitary.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceNoGraphCorrectedActionDataR36.Unitary.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceNoGraphCorrectedActionDataR36.Unitary.torusFintype"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceOrbitExactNormalizationR36 `Feit.SourceOrbitExactNormalizationR36.lower_return
  unless declaration.toString == "_private.Feit.SourceOrbitExactNormalizationR36.0.Feit.SourceOrbitExactNormalizationR36.lower_return" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceOrbitExactNormalizationR36 `Feit.SourceOrbitExactNormalizationR36.Linear.original_inner
  unless declaration.toString == "_private.Feit.SourceOrbitExactNormalizationR36.0.Feit.SourceOrbitExactNormalizationR36.Linear.original_inner" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.SourceOrbitExactNormalizationR36.Linear.exists_same_word_normalization
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceOrbitExactNormalizationR36 `Feit.SourceOrbitExactNormalizationR36.Unitary.original_inner
  unless declaration.toString == "_private.Feit.SourceOrbitExactNormalizationR36.0.Feit.SourceOrbitExactNormalizationR36.Unitary.original_inner" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.SourceOrbitExactNormalizationR36.Unitary.exists_same_word_normalization
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceNoGraphCorrectedActionDataR36 `Feit.SourceNoGraphCorrectedActionDataR36.corrected_quotient
  unless declaration.toString == "_private.Feit.SourceNoGraphCorrectedActionDataR36.0.Feit.SourceNoGraphCorrectedActionDataR36.corrected_quotient" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.SourceNoGraphCorrectedActionDataR36.Linear.exists_corrected_action_data
feit_assert_only_standard_axioms Feit.SourceNoGraphCorrectedActionDataR36.Unitary.exists_corrected_action_data
feit_assert_only_standard_axioms Feit.SourceOrbitExactNormalizationR36.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceOrbitExactNormalizationR36.Unitary.torusFintype
feit_assert_only_standard_axioms Feit.SourceNoGraphCorrectedActionDataR36.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceNoGraphCorrectedActionDataR36.Unitary.torusFintype
feit_assert_module_axioms Feit.SourceOrbitExactNormalizationR36
feit_assert_module_axioms Feit.SourceNoGraphCorrectedActionDataR36
