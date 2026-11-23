import Feit.AxiomGate
import Feit.CyclicJoiningFixedFieldR29
import Feit.G2OriginalKFixedMatchedR29
import Feit.G2PlusOddExceptionalInputR29
import Feit.G2PlusOriginalOddConclusionR29

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.CyclicJoiningFixedFieldR29.exists_fixed_extension
  unless declaration.toString == "Feit.CyclicJoiningFixedFieldR29.exists_fixed_extension" do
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
  let declaration := `Feit.G2OriginalKFixedMatchedR29.lower_field
  unless declaration.toString == "Feit.G2OriginalKFixedMatchedR29.lower_field" do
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
  let declaration := `Feit.G2PlusOriginalOddConclusionR29.quotient_factors
  unless declaration.toString == "Feit.G2PlusOriginalOddConclusionR29.quotient_factors" do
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
  let declaration := `Feit.G2PlusOriginalOddConclusionR29.negativeThree_field_le
  unless declaration.toString == "Feit.G2PlusOriginalOddConclusionR29.negativeThree_field_le" do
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
  let declaration := `Feit.G2PlusOriginalOddConclusionR29.exists_original_upper
  unless declaration.toString == "Feit.G2PlusOriginalOddConclusionR29.exists_original_upper" do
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
  let declaration := `Feit.G2PlusOriginalOddConclusionR29.exists_original_odd_matched
  unless declaration.toString == "Feit.G2PlusOriginalOddConclusionR29.exists_original_odd_matched" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.normalCharacter_invariant_on_subgroup
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.normalCharacter_invariant_on_subgroup" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.rational_odd_extension
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.rational_odd_extension" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.joined_rational_odd_extension
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.joined_rational_odd_extension" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.input_witness
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.input_witness" do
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
  let declaration := `Feit.G2OriginalKFixedMatchedR29.realization
  unless declaration.toString == "Feit.G2OriginalKFixedMatchedR29.realization" do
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
  let declaration := `Feit.G2PlusOddExceptionalInputR29.Input
  unless declaration.toString == "Feit.G2PlusOddExceptionalInputR29.Input" do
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
  for moduleName in #[`Feit.CyclicJoiningFixedFieldR29, `Feit.G2OriginalKFixedMatchedR29, `Feit.G2PlusOddExceptionalInputR29, `Feit.G2PlusOriginalOddConclusionR29] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CyclicJoiningFixedFieldR29.exists_fixed_extension
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalKFixedMatchedR29.lower_field
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusOriginalOddConclusionR29.quotient_factors
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusOriginalOddConclusionR29.negativeThree_field_le
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusOriginalOddConclusionR29.exists_original_upper
feit_assert_no_direct_conclusion_hypothesis Feit.G2PlusOriginalOddConclusionR29.exists_original_odd_matched
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.normalCharacter_invariant_on_subgroup
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.normalCharacter_invariant_on_subgroup" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.rational_odd_extension
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.rational_odd_extension" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.joined_rational_odd_extension
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.joined_rational_odd_extension" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.input_witness
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.input_witness" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := `Feit.G2PlusOriginalOddConclusionR29.exists_original_upper
  unless declaration.toString == "Feit.G2PlusOriginalOddConclusionR29.exists_original_upper" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2PlusOriginalOddConclusionR29.exists_original_odd_matched
  unless declaration.toString == "Feit.G2PlusOriginalOddConclusionR29.exists_original_odd_matched" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2PlusOddExceptionalInputR29.Input
  unless declaration.toString == "Feit.G2PlusOddExceptionalInputR29.Input" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2PlusOriginalOddConclusionR29.exists_original_upper
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Exists 2 do
        throwError "Expected outer existential on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
        logInfo m!"FEIT_EXISTENTIAL_DOMAIN {declaration}: {domain}"
run_cmd do
  let declaration := `Feit.G2PlusOriginalOddConclusionR29.exists_original_odd_matched
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Exists 2 do
        throwError "Expected outer existential on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
        logInfo m!"FEIT_EXISTENTIAL_DOMAIN {declaration}: {domain}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.G2PlusOddExceptionalInputR29.Input"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.G2PlusOddExceptionalInputR29.Input
run_cmd do
  logInfo "FEIT_BODY_END Feit.G2PlusOddExceptionalInputR29.Input"
feit_assert_only_standard_axioms Feit.CyclicJoiningFixedFieldR29.exists_fixed_extension
feit_assert_only_standard_axioms Feit.G2OriginalKFixedMatchedR29.lower_field
feit_assert_only_standard_axioms Feit.G2PlusOriginalOddConclusionR29.quotient_factors
feit_assert_only_standard_axioms Feit.G2PlusOriginalOddConclusionR29.negativeThree_field_le
feit_assert_only_standard_axioms Feit.G2PlusOriginalOddConclusionR29.exists_original_upper
feit_assert_only_standard_axioms Feit.G2PlusOriginalOddConclusionR29.exists_original_odd_matched
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.normalCharacter_invariant_on_subgroup
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.normalCharacter_invariant_on_subgroup" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.rational_odd_extension
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.rational_odd_extension" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.joined_rational_odd_extension
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.joined_rational_odd_extension" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2PlusOriginalOddConclusionR29 `Feit.G2PlusOriginalOddConclusionR29.input_witness
  unless declaration.toString == "_private.Feit.G2PlusOriginalOddConclusionR29.0.Feit.G2PlusOriginalOddConclusionR29.input_witness" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.G2OriginalKFixedMatchedR29.realization
feit_assert_only_standard_axioms Feit.G2PlusOddExceptionalInputR29.Input
feit_assert_module_axioms Feit.CyclicJoiningFixedFieldR29
feit_assert_module_axioms Feit.G2OriginalKFixedMatchedR29
feit_assert_module_axioms Feit.G2PlusOddExceptionalInputR29
feit_assert_module_axioms Feit.G2PlusOriginalOddConclusionR29
