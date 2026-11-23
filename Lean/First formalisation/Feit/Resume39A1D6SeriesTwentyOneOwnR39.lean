import Feit.AxiomGate
import Feit.E7OddConnectedInvolutionSeriesR39

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_zero_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_zero_card" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_1_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_1_card" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_2_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_2_card" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_4_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_4_card" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_5_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_5_card" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.weight_normalization
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.weight_normalization" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.middle_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.middle_card" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.principal_labels_card
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.principal_labels_card" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.b2_labels_card
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.b2_labels_card" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.series_labels_card
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.series_labels_card" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.quotient_lines
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.quotient_lines" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.epsilon_not_self
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.epsilon_not_self" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.actual_restriction
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.actual_restriction" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.restriction_injective
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.restriction_injective" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.translated_restriction
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.translated_restriction" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.self_pairing_ne_zero
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.self_pairing_ne_zero" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.original_series
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.original_series" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.MiddlePairs
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.MiddlePairs" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.D6PrincipalLabels
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.D6PrincipalLabels" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.B2Labels
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.B2Labels" do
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
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.SeriesLabels
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.SeriesLabels" do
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
  for moduleName in #[`Feit.E7OddConnectedInvolutionSeriesR39] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_zero_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_zero_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_1_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_1_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_2_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_2_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_4_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_4_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_5_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_5_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.weight_normalization
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.weight_normalization" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.middle_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.middle_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddConnectedInvolutionSeriesR39.principal_labels_card
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddConnectedInvolutionSeriesR39.b2_labels_card
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddConnectedInvolutionSeriesR39.series_labels_card
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.quotient_lines
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.quotient_lines" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.epsilon_not_self
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.epsilon_not_self" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddConnectedInvolutionSeriesR39.actual_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddConnectedInvolutionSeriesR39.restriction_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddConnectedInvolutionSeriesR39.translated_restriction
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.self_pairing_ne_zero
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.self_pairing_ne_zero" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.E7OddConnectedInvolutionSeriesR39.original_series
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.principal_labels_card
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.principal_labels_card" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.b2_labels_card
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.b2_labels_card" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.series_labels_card
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.series_labels_card" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.actual_restriction
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.actual_restriction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.restriction_injective
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.restriction_injective" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.translated_restriction
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.translated_restriction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.original_series
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.original_series" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.MiddlePairs
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.MiddlePairs" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.D6PrincipalLabels
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.D6PrincipalLabels" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.B2Labels
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.B2Labels" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OddConnectedInvolutionSeriesR39.SeriesLabels
  unless declaration.toString == "Feit.E7OddConnectedInvolutionSeriesR39.SeriesLabels" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OddConnectedInvolutionSeriesR39.MiddlePairs"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OddConnectedInvolutionSeriesR39.MiddlePairs
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OddConnectedInvolutionSeriesR39.MiddlePairs"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OddConnectedInvolutionSeriesR39.D6PrincipalLabels"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OddConnectedInvolutionSeriesR39.D6PrincipalLabels
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OddConnectedInvolutionSeriesR39.D6PrincipalLabels"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OddConnectedInvolutionSeriesR39.B2Labels"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OddConnectedInvolutionSeriesR39.B2Labels
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OddConnectedInvolutionSeriesR39.B2Labels"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OddConnectedInvolutionSeriesR39.SeriesLabels"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OddConnectedInvolutionSeriesR39.SeriesLabels
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OddConnectedInvolutionSeriesR39.SeriesLabels"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_zero_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_zero_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_1_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_1_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_2_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_2_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_4_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_4_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.partition_5_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.partition_5_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.weight_normalization
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.weight_normalization" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.middle_card
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.middle_card" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.principal_labels_card
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.b2_labels_card
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.series_labels_card
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.quotient_lines
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.quotient_lines" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.epsilon_not_self
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.epsilon_not_self" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.actual_restriction
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.restriction_injective
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.translated_restriction
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OddConnectedInvolutionSeriesR39 `Feit.E7OddConnectedInvolutionSeriesR39.self_pairing_ne_zero
  unless declaration.toString == "_private.Feit.E7OddConnectedInvolutionSeriesR39.0.Feit.E7OddConnectedInvolutionSeriesR39.self_pairing_ne_zero" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.original_series
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.MiddlePairs
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.D6PrincipalLabels
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.B2Labels
feit_assert_only_standard_axioms Feit.E7OddConnectedInvolutionSeriesR39.SeriesLabels
feit_assert_module_axioms Feit.E7OddConnectedInvolutionSeriesR39
