import Feit.AxiomGate
import Feit.TrialityPrincipalFixedUpperR33
import Feit.TrialityC4MatchedPairR33
import Feit.MatchedPairJointCharactersR33
import Feit.TrialityUnipotentConclusionR33

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.TrialityPrincipalFixedUpperR33.exists_fixed_upper
  unless declaration.toString == "Feit.TrialityPrincipalFixedUpperR33.exists_fixed_upper" do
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
  let declaration := `Feit.TrialityC4MatchedPairR33.positive_word_power
  unless declaration.toString == "Feit.TrialityC4MatchedPairR33.positive_word_power" do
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
  let declaration := `Feit.TrialityC4MatchedPairR33.matched_of_same_upper
  unless declaration.toString == "Feit.TrialityC4MatchedPairR33.matched_of_same_upper" do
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
  let declaration := `Feit.MatchedPairJointCharactersR33.exists_witnesses
  unless declaration.toString == "Feit.MatchedPairJointCharactersR33.exists_witnesses" do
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
  let declaration := `Feit.TrialityUnipotentConclusionR33.Witness.upper_affords_original
  unless declaration.toString == "Feit.TrialityUnipotentConclusionR33.Witness.upper_affords_original" do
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
  let declaration := `Feit.TrialityUnipotentConclusionR33.Witness.upper_restrict_original
  unless declaration.toString == "Feit.TrialityUnipotentConclusionR33.Witness.upper_restrict_original" do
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
  let declaration := `Feit.MatchedPairJointCharactersR33.Witnesses
  unless declaration.toString == "Feit.MatchedPairJointCharactersR33.Witnesses" do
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
  let declaration := `Feit.TrialityUnipotentConclusionR33.Witness
  unless declaration.toString == "Feit.TrialityUnipotentConclusionR33.Witness" do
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
  let declaration := `Feit.TrialityUnipotentConclusionR33.ofPair
  unless declaration.toString == "Feit.TrialityUnipotentConclusionR33.ofPair" do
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
  let declaration := `Feit.TrialityUnipotentConclusionR33.Witness.realization
  unless declaration.toString == "Feit.TrialityUnipotentConclusionR33.Witness.realization" do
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
  for moduleName in #[`Feit.TrialityPrincipalFixedUpperR33, `Feit.TrialityC4MatchedPairR33, `Feit.MatchedPairJointCharactersR33, `Feit.TrialityUnipotentConclusionR33] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPrincipalFixedUpperR33.exists_fixed_upper
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityC4MatchedPairR33.positive_word_power
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityC4MatchedPairR33.matched_of_same_upper
feit_assert_no_direct_conclusion_hypothesis Feit.MatchedPairJointCharactersR33.exists_witnesses
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentConclusionR33.Witness.upper_affords_original
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentConclusionR33.Witness.upper_restrict_original
run_cmd do
  let declaration := `Feit.MatchedPairJointCharactersR33.exists_witnesses
  unless declaration.toString == "Feit.MatchedPairJointCharactersR33.exists_witnesses" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityUnipotentConclusionR33.ofPair
  unless declaration.toString == "Feit.TrialityUnipotentConclusionR33.ofPair" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityUnipotentConclusionR33.Witness.realization
  unless declaration.toString == "Feit.TrialityUnipotentConclusionR33.Witness.realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityUnipotentConclusionR33.Witness.upper_restrict_original
  unless declaration.toString == "Feit.TrialityUnipotentConclusionR33.Witness.upper_restrict_original" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityUnipotentConclusionR33.ofPair"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityUnipotentConclusionR33.ofPair
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityUnipotentConclusionR33.ofPair"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.TrialityUnipotentConclusionR33.Witness.realization"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.TrialityUnipotentConclusionR33.Witness.realization
run_cmd do
  logInfo "FEIT_BODY_END Feit.TrialityUnipotentConclusionR33.Witness.realization"
run_cmd do
  let declaration := `Feit.MatchedPairJointCharactersR33.Witnesses.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => ((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.TrialityUnipotentConclusionR33.Witness.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => ((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.TrialityPrincipalFixedUpperR33.exists_fixed_upper
feit_assert_only_standard_axioms Feit.TrialityC4MatchedPairR33.positive_word_power
feit_assert_only_standard_axioms Feit.TrialityC4MatchedPairR33.matched_of_same_upper
feit_assert_only_standard_axioms Feit.MatchedPairJointCharactersR33.exists_witnesses
feit_assert_only_standard_axioms Feit.TrialityUnipotentConclusionR33.Witness.upper_affords_original
feit_assert_only_standard_axioms Feit.TrialityUnipotentConclusionR33.Witness.upper_restrict_original
feit_assert_only_standard_axioms Feit.MatchedPairJointCharactersR33.Witnesses
feit_assert_only_standard_axioms Feit.TrialityUnipotentConclusionR33.Witness
feit_assert_only_standard_axioms Feit.TrialityUnipotentConclusionR33.ofPair
feit_assert_only_standard_axioms Feit.TrialityUnipotentConclusionR33.Witness.realization
feit_assert_module_axioms Feit.TrialityPrincipalFixedUpperR33
feit_assert_module_axioms Feit.TrialityC4MatchedPairR33
feit_assert_module_axioms Feit.MatchedPairJointCharactersR33
feit_assert_module_axioms Feit.TrialityUnipotentConclusionR33
