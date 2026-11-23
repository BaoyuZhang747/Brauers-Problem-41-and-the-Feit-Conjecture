import Feit.AxiomGate
import Feit.EvenSymplecticC4LowerR33
import Feit.EvenSymplecticC4MatchedR33
import Feit.EvenSymplecticHCOriginalR33

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.EvenSymplecticC4LowerR33.positive
  unless declaration.toString == "Feit.EvenSymplecticC4LowerR33.positive" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.EvenSymplecticC4LowerR33 `Feit.EvenSymplecticC4LowerR33.negative_of_parameter_norm
  unless declaration.toString == "_private.Feit.EvenSymplecticC4LowerR33.0.Feit.EvenSymplecticC4LowerR33.negative_of_parameter_norm" do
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
  let declaration := `Feit.EvenSymplecticC4LowerR33.negative
  unless declaration.toString == "Feit.EvenSymplecticC4LowerR33.negative" do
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
  let declaration := `Feit.EvenSymplecticC4MatchedR33.exists_matched
  unless declaration.toString == "Feit.EvenSymplecticC4MatchedR33.exists_matched" do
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
  let declaration := `Feit.EvenSymplecticHCOriginalR33.toral_from_original
  unless declaration.toString == "Feit.EvenSymplecticHCOriginalR33.toral_from_original" do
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
  let declaration := `Feit.EvenSymplecticHCOriginalR33.nontoral_from_original
  unless declaration.toString == "Feit.EvenSymplecticHCOriginalR33.nontoral_from_original" do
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
  for moduleName in #[`Feit.EvenSymplecticC4LowerR33, `Feit.EvenSymplecticC4MatchedR33, `Feit.EvenSymplecticHCOriginalR33] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticC4LowerR33.positive
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.EvenSymplecticC4LowerR33 `Feit.EvenSymplecticC4LowerR33.negative_of_parameter_norm
  unless declaration.toString == "_private.Feit.EvenSymplecticC4LowerR33.0.Feit.EvenSymplecticC4LowerR33.negative_of_parameter_norm" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticC4LowerR33.negative
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticC4MatchedR33.exists_matched
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticHCOriginalR33.toral_from_original
feit_assert_no_direct_conclusion_hypothesis Feit.EvenSymplecticHCOriginalR33.nontoral_from_original
run_cmd do
  let declaration := `Feit.EvenSymplecticHCOriginalR33.toral_from_original
  unless declaration.toString == "Feit.EvenSymplecticHCOriginalR33.toral_from_original" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.EvenSymplecticHCOriginalR33.nontoral_from_original
  unless declaration.toString == "Feit.EvenSymplecticHCOriginalR33.nontoral_from_original" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.EvenSymplecticC4LowerR33.positive
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.EvenSymplecticC4LowerR33 `Feit.EvenSymplecticC4LowerR33.negative_of_parameter_norm
  unless declaration.toString == "_private.Feit.EvenSymplecticC4LowerR33.0.Feit.EvenSymplecticC4LowerR33.negative_of_parameter_norm" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.EvenSymplecticC4LowerR33.negative
feit_assert_only_standard_axioms Feit.EvenSymplecticC4MatchedR33.exists_matched
feit_assert_only_standard_axioms Feit.EvenSymplecticHCOriginalR33.toral_from_original
feit_assert_only_standard_axioms Feit.EvenSymplecticHCOriginalR33.nontoral_from_original
feit_assert_module_axioms Feit.EvenSymplecticC4LowerR33
feit_assert_module_axioms Feit.EvenSymplecticC4MatchedR33
feit_assert_module_axioms Feit.EvenSymplecticHCOriginalR33
