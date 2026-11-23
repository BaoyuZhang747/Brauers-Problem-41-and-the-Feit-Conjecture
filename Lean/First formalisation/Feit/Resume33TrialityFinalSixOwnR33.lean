import Feit.AxiomGate
import Feit.TrialityPrincipalOriginalMatchedR33
import Feit.TrialityCuspidalMatchedR33
import Feit.TrialityCuspidalOddR33
import Feit.TrialityNegativeEvenMatchedR33
import Feit.TrialityNegativeOriginalR33
import Feit.TrialityPositiveCuspidalOriginalR33

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.TrialityPrincipalOriginalMatchedR33.exists_original_principal_matched
  unless declaration.toString == "Feit.TrialityPrincipalOriginalMatchedR33.exists_original_principal_matched" do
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
  let declaration := `Feit.TrialityPrincipalOriginalMatchedR33.original_odd_principal
  unless declaration.toString == "Feit.TrialityPrincipalOriginalMatchedR33.original_odd_principal" do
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
  let declaration := `Feit.TrialityPrincipalOriginalMatchedR33.original_even_principal
  unless declaration.toString == "Feit.TrialityPrincipalOriginalMatchedR33.original_even_principal" do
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
  let declaration := `Feit.TrialityCuspidalMatchedR33.exists_raw_matched
  unless declaration.toString == "Feit.TrialityCuspidalMatchedR33.exists_raw_matched" do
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
  let declaration := `Feit.TrialityCuspidalOddR33.exists_original_odd_matched
  unless declaration.toString == "Feit.TrialityCuspidalOddR33.exists_original_odd_matched" do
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
  let declaration := `Feit.TrialityNegativeEvenMatchedR33.exists_original_negative_even
  unless declaration.toString == "Feit.TrialityNegativeEvenMatchedR33.exists_original_negative_even" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.TrialityNegativeOriginalR33 `Feit.TrialityNegativeOriginalR33.negative_root
  unless declaration.toString == "_private.Feit.TrialityNegativeOriginalR33.0.Feit.TrialityNegativeOriginalR33.negative_root" do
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
  let declaration := `Feit.TrialityNegativeOriginalR33.even_from_uniform
  unless declaration.toString == "Feit.TrialityNegativeOriginalR33.even_from_uniform" do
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
  let declaration := `Feit.TrialityNegativeOriginalR33.odd_from_uniform
  unless declaration.toString == "Feit.TrialityNegativeOriginalR33.odd_from_uniform" do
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
  let declaration := `Feit.TrialityPositiveCuspidalOriginalR33.exists_positive_from_fixed
  unless declaration.toString == "Feit.TrialityPositiveCuspidalOriginalR33.exists_positive_from_fixed" do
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
  let declaration := `Feit.TrialityPositiveCuspidalOriginalR33.exists_original_positive_odd
  unless declaration.toString == "Feit.TrialityPositiveCuspidalOriginalR33.exists_original_positive_odd" do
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
  let declaration := `Feit.TrialityPositiveCuspidalOriginalR33.exists_original_positive_even
  unless declaration.toString == "Feit.TrialityPositiveCuspidalOriginalR33.exists_original_positive_even" do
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
  let declaration := `Feit.TrialityPositiveCuspidalOriginalR33.original_positive_odd_from_completion
  unless declaration.toString == "Feit.TrialityPositiveCuspidalOriginalR33.original_positive_odd_from_completion" do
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
  let declaration := `Feit.TrialityPositiveCuspidalOriginalR33.original_positive_even_from_completion
  unless declaration.toString == "Feit.TrialityPositiveCuspidalOriginalR33.original_positive_even_from_completion" do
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
  let declaration := `Feit.TrialityNegativeOriginalR33.compatibleModels
  unless declaration.toString == "Feit.TrialityNegativeOriginalR33.compatibleModels" do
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
  let declaration := `Feit.TrialityNegativeOriginalR33.UniformRaw
  unless declaration.toString == "Feit.TrialityNegativeOriginalR33.UniformRaw" do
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
  let declaration := `Feit.TrialityNegativeOriginalR33.UniformCompare
  unless declaration.toString == "Feit.TrialityNegativeOriginalR33.UniformCompare" do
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
  let declaration := `Feit.TrialityPositiveCuspidalOriginalR33.positiveModels
  unless declaration.toString == "Feit.TrialityPositiveCuspidalOriginalR33.positiveModels" do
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
  for moduleName in #[`Feit.TrialityPrincipalOriginalMatchedR33, `Feit.TrialityCuspidalMatchedR33, `Feit.TrialityCuspidalOddR33, `Feit.TrialityNegativeEvenMatchedR33, `Feit.TrialityNegativeOriginalR33, `Feit.TrialityPositiveCuspidalOriginalR33] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPrincipalOriginalMatchedR33.exists_original_principal_matched
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPrincipalOriginalMatchedR33.original_odd_principal
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPrincipalOriginalMatchedR33.original_even_principal
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCuspidalMatchedR33.exists_raw_matched
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityCuspidalOddR33.exists_original_odd_matched
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNegativeEvenMatchedR33.exists_original_negative_even
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TrialityNegativeOriginalR33 `Feit.TrialityNegativeOriginalR33.negative_root
  unless declaration.toString == "_private.Feit.TrialityNegativeOriginalR33.0.Feit.TrialityNegativeOriginalR33.negative_root" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNegativeOriginalR33.even_from_uniform
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNegativeOriginalR33.odd_from_uniform
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPositiveCuspidalOriginalR33.exists_positive_from_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPositiveCuspidalOriginalR33.exists_original_positive_odd
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPositiveCuspidalOriginalR33.exists_original_positive_even
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPositiveCuspidalOriginalR33.original_positive_odd_from_completion
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPositiveCuspidalOriginalR33.original_positive_even_from_completion
run_cmd do
  let declaration := `Feit.TrialityPrincipalOriginalMatchedR33.original_odd_principal
  unless declaration.toString == "Feit.TrialityPrincipalOriginalMatchedR33.original_odd_principal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityPrincipalOriginalMatchedR33.original_even_principal
  unless declaration.toString == "Feit.TrialityPrincipalOriginalMatchedR33.original_even_principal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityPositiveCuspidalOriginalR33.original_positive_odd_from_completion
  unless declaration.toString == "Feit.TrialityPositiveCuspidalOriginalR33.original_positive_odd_from_completion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityPositiveCuspidalOriginalR33.original_positive_even_from_completion
  unless declaration.toString == "Feit.TrialityPositiveCuspidalOriginalR33.original_positive_even_from_completion" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityNegativeOriginalR33.even_from_uniform
  unless declaration.toString == "Feit.TrialityNegativeOriginalR33.even_from_uniform" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityNegativeOriginalR33.odd_from_uniform
  unless declaration.toString == "Feit.TrialityNegativeOriginalR33.odd_from_uniform" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityNegativeOriginalR33.UniformRaw
  unless declaration.toString == "Feit.TrialityNegativeOriginalR33.UniformRaw" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityNegativeOriginalR33.UniformCompare
  unless declaration.toString == "Feit.TrialityNegativeOriginalR33.UniformCompare" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityNegativeOriginalR33.UniformRaw"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityNegativeOriginalR33.UniformRaw
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityNegativeOriginalR33.UniformRaw"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityNegativeOriginalR33.UniformCompare"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityNegativeOriginalR33.UniformCompare
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityNegativeOriginalR33.UniformCompare"
feit_assert_only_standard_axioms Feit.TrialityPrincipalOriginalMatchedR33.exists_original_principal_matched
feit_assert_only_standard_axioms Feit.TrialityPrincipalOriginalMatchedR33.original_odd_principal
feit_assert_only_standard_axioms Feit.TrialityPrincipalOriginalMatchedR33.original_even_principal
feit_assert_only_standard_axioms Feit.TrialityCuspidalMatchedR33.exists_raw_matched
feit_assert_only_standard_axioms Feit.TrialityCuspidalOddR33.exists_original_odd_matched
feit_assert_only_standard_axioms Feit.TrialityNegativeEvenMatchedR33.exists_original_negative_even
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TrialityNegativeOriginalR33 `Feit.TrialityNegativeOriginalR33.negative_root
  unless declaration.toString == "_private.Feit.TrialityNegativeOriginalR33.0.Feit.TrialityNegativeOriginalR33.negative_root" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.TrialityNegativeOriginalR33.even_from_uniform
feit_assert_only_standard_axioms Feit.TrialityNegativeOriginalR33.odd_from_uniform
feit_assert_only_standard_axioms Feit.TrialityPositiveCuspidalOriginalR33.exists_positive_from_fixed
feit_assert_only_standard_axioms Feit.TrialityPositiveCuspidalOriginalR33.exists_original_positive_odd
feit_assert_only_standard_axioms Feit.TrialityPositiveCuspidalOriginalR33.exists_original_positive_even
feit_assert_only_standard_axioms Feit.TrialityPositiveCuspidalOriginalR33.original_positive_odd_from_completion
feit_assert_only_standard_axioms Feit.TrialityPositiveCuspidalOriginalR33.original_positive_even_from_completion
feit_assert_only_standard_axioms Feit.TrialityNegativeOriginalR33.compatibleModels
feit_assert_only_standard_axioms Feit.TrialityNegativeOriginalR33.UniformRaw
feit_assert_only_standard_axioms Feit.TrialityNegativeOriginalR33.UniformCompare
feit_assert_only_standard_axioms Feit.TrialityPositiveCuspidalOriginalR33.positiveModels
feit_assert_module_axioms Feit.TrialityPrincipalOriginalMatchedR33
feit_assert_module_axioms Feit.TrialityCuspidalMatchedR33
feit_assert_module_axioms Feit.TrialityCuspidalOddR33
feit_assert_module_axioms Feit.TrialityNegativeEvenMatchedR33
feit_assert_module_axioms Feit.TrialityNegativeOriginalR33
feit_assert_module_axioms Feit.TrialityPositiveCuspidalOriginalR33
