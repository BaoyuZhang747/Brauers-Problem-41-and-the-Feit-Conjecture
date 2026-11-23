import Feit.AxiomGate
import Feit.DoubleCoverAutomorphismCasesR36
import Feit.CoverTwoG24MovedOriginalR36
import Feit.CoverTwoG24FixedOriginalR37
import Feit.DoubleCoverOriginalAmbientR37
import Feit.DoubleCoverOriginalCentralizerR36
import Feit.DoubleCoverQuotientCentralizerR37
import Feit.DoubleCoverOuterEvenR37
import Feit.CoverTwoG24OuterTwentyFourR36
import Feit.DoubleCoverQuadraticPeriodR37
import Feit.DoubleCoverOriginalRealizationR37

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.DoubleCoverAutomorphismCasesR36.automorphism_cases
  unless declaration.toString == "Feit.DoubleCoverAutomorphismCasesR36.automorphism_cases" do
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
  let declaration := `Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_moved
  unless declaration.toString == "Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_moved" do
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
  let declaration := `Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_fixed
  unless declaration.toString == "Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_fixed" do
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
  let declaration := `Feit.CoverTwoG24MovedOriginalR36.original_moved
  unless declaration.toString == "Feit.CoverTwoG24MovedOriginalR36.original_moved" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.CoverTwoG24FixedOriginalR37 `Feit.CoverTwoG24FixedOriginalR37.same_line_matched
  unless declaration.toString == "_private.Feit.CoverTwoG24FixedOriginalR37.0.Feit.CoverTwoG24FixedOriginalR37.same_line_matched" do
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
  let declaration := `Feit.CoverTwoG24FixedOriginalR37.derived_element
  unless declaration.toString == "Feit.CoverTwoG24FixedOriginalR37.derived_element" do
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
  let declaration := `Feit.CoverTwoG24FixedOriginalR37.original_fixed_from_derived_element
  unless declaration.toString == "Feit.CoverTwoG24FixedOriginalR37.original_fixed_from_derived_element" do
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
  let declaration := `Feit.DoubleCoverOriginalAmbientR37.induced_square
  unless declaration.toString == "Feit.DoubleCoverOriginalAmbientR37.induced_square" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.generator_order_two
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.generator_order_two" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.generator_spans_right
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.generator_spans_right" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.right_cases
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.right_cases" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.rightMap_generator
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.rightMap_generator" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_apply
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_apply" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_inl
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_inl" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_generator
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_generator" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_injective
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_injective" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_surjective
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_surjective" do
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
  let declaration := `Feit.DoubleCoverOriginalAmbientR37.equivalence_inl
  unless declaration.toString == "Feit.DoubleCoverOriginalAmbientR37.equivalence_inl" do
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
  let declaration := `Feit.DoubleCoverOriginalAmbientR37.equivalence_generator
  unless declaration.toString == "Feit.DoubleCoverOriginalAmbientR37.equivalence_generator" do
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
  let declaration := `Feit.DoubleCoverOriginalCentralizerR36.centralizer_le
  unless declaration.toString == "Feit.DoubleCoverOriginalCentralizerR36.centralizer_le" do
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
  let declaration := `Feit.DoubleCoverOriginalCentralizerR36.centralizer_eq_embedded_center
  unless declaration.toString == "Feit.DoubleCoverOriginalCentralizerR36.centralizer_eq_embedded_center" do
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
  let declaration := `Feit.DoubleCoverQuotientCentralizerR37.noninner_on_range
  unless declaration.toString == "Feit.DoubleCoverQuotientCentralizerR37.noninner_on_range" do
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
  let declaration := `Feit.DoubleCoverQuotientCentralizerR37.centralizer_eq_original_center
  unless declaration.toString == "Feit.DoubleCoverQuotientCentralizerR37.centralizer_eq_original_center" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOuterEvenR37 `Feit.DoubleCoverOuterEvenR37.carrier_proper
  unless declaration.toString == "_private.Feit.DoubleCoverOuterEvenR37.0.Feit.DoubleCoverOuterEvenR37.carrier_proper" do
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
  let declaration := `Feit.DoubleCoverOuterEvenR37.power_compatible
  unless declaration.toString == "Feit.DoubleCoverOuterEvenR37.power_compatible" do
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
  let declaration := `Feit.DoubleCoverOuterEvenR37.original_outer_even
  unless declaration.toString == "Feit.DoubleCoverOuterEvenR37.original_outer_even" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.CoverTwoG24OuterTwentyFourR36 `Feit.CoverTwoG24OuterTwentyFourR36.carrier_proper
  unless declaration.toString == "_private.Feit.CoverTwoG24OuterTwentyFourR36.0.Feit.CoverTwoG24OuterTwentyFourR36.carrier_proper" do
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
  let declaration := `Feit.CoverTwoG24OuterTwentyFourR36.power_compatible
  unless declaration.toString == "Feit.CoverTwoG24OuterTwentyFourR36.power_compatible" do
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
  let declaration := `Feit.CoverTwoG24OuterTwentyFourR36.original_outer24
  unless declaration.toString == "Feit.CoverTwoG24OuterTwentyFourR36.original_outer24" do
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
  let declaration := `Feit.DoubleCoverQuadraticPeriodR37.adjoin_le_of_period_square
  unless declaration.toString == "Feit.DoubleCoverQuadraticPeriodR37.adjoin_le_of_period_square" do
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
  let declaration := `Feit.DoubleCoverOriginalRealizationR37.conjugation_image_full
  unless declaration.toString == "Feit.DoubleCoverOriginalRealizationR37.conjugation_image_full" do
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
  let declaration := `Feit.DoubleCoverOriginalRealizationR37.original_realization
  unless declaration.toString == "Feit.DoubleCoverOriginalRealizationR37.original_realization" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.rightMap
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.rightMap" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal" do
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
  let declaration := `Feit.DoubleCoverOriginalAmbientR37.equivalence
  unless declaration.toString == "Feit.DoubleCoverOriginalAmbientR37.equivalence" do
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
  for moduleName in #[`Feit.DoubleCoverAutomorphismCasesR36, `Feit.CoverTwoG24MovedOriginalR36, `Feit.CoverTwoG24FixedOriginalR37, `Feit.DoubleCoverOriginalAmbientR37, `Feit.DoubleCoverOriginalCentralizerR36, `Feit.DoubleCoverQuotientCentralizerR37, `Feit.DoubleCoverOuterEvenR37, `Feit.CoverTwoG24OuterTwentyFourR36, `Feit.DoubleCoverQuadraticPeriodR37, `Feit.DoubleCoverOriginalRealizationR37] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverAutomorphismCasesR36.automorphism_cases
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_moved
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24MovedOriginalR36.original_moved
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CoverTwoG24FixedOriginalR37 `Feit.CoverTwoG24FixedOriginalR37.same_line_matched
  unless declaration.toString == "_private.Feit.CoverTwoG24FixedOriginalR37.0.Feit.CoverTwoG24FixedOriginalR37.same_line_matched" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24FixedOriginalR37.derived_element
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24FixedOriginalR37.original_fixed_from_derived_element
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOriginalAmbientR37.induced_square
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.generator_order_two
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.generator_order_two" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.generator_spans_right
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.generator_spans_right" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.right_cases
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.right_cases" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.rightMap_generator
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.rightMap_generator" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_apply
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_apply" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_inl
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_inl" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_generator
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_generator" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_injective
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_surjective
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_surjective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOriginalAmbientR37.equivalence_inl
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOriginalAmbientR37.equivalence_generator
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOriginalCentralizerR36.centralizer_le
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOriginalCentralizerR36.centralizer_eq_embedded_center
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverQuotientCentralizerR37.noninner_on_range
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverQuotientCentralizerR37.centralizer_eq_original_center
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOuterEvenR37 `Feit.DoubleCoverOuterEvenR37.carrier_proper
  unless declaration.toString == "_private.Feit.DoubleCoverOuterEvenR37.0.Feit.DoubleCoverOuterEvenR37.carrier_proper" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOuterEvenR37.power_compatible
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOuterEvenR37.original_outer_even
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CoverTwoG24OuterTwentyFourR36 `Feit.CoverTwoG24OuterTwentyFourR36.carrier_proper
  unless declaration.toString == "_private.Feit.CoverTwoG24OuterTwentyFourR36.0.Feit.CoverTwoG24OuterTwentyFourR36.carrier_proper" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24OuterTwentyFourR36.power_compatible
feit_assert_no_direct_conclusion_hypothesis Feit.CoverTwoG24OuterTwentyFourR36.original_outer24
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverQuadraticPeriodR37.adjoin_le_of_period_square
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOriginalRealizationR37.conjugation_image_full
feit_assert_no_direct_conclusion_hypothesis Feit.DoubleCoverOriginalRealizationR37.original_realization
run_cmd do
  let declaration := `Feit.DoubleCoverAutomorphismCasesR36.automorphism_cases
  unless declaration.toString == "Feit.DoubleCoverAutomorphismCasesR36.automorphism_cases" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_moved
  unless declaration.toString == "Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_moved" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_fixed
  unless declaration.toString == "Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_fixed" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.CoverTwoG24MovedOriginalR36.original_moved
  unless declaration.toString == "Feit.CoverTwoG24MovedOriginalR36.original_moved" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.CoverTwoG24FixedOriginalR37.derived_element
  unless declaration.toString == "Feit.CoverTwoG24FixedOriginalR37.derived_element" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.CoverTwoG24FixedOriginalR37.original_fixed_from_derived_element
  unless declaration.toString == "Feit.CoverTwoG24FixedOriginalR37.original_fixed_from_derived_element" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOriginalAmbientR37.induced_square
  unless declaration.toString == "Feit.DoubleCoverOriginalAmbientR37.induced_square" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOriginalAmbientR37.equivalence_inl
  unless declaration.toString == "Feit.DoubleCoverOriginalAmbientR37.equivalence_inl" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOriginalAmbientR37.equivalence_generator
  unless declaration.toString == "Feit.DoubleCoverOriginalAmbientR37.equivalence_generator" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOriginalCentralizerR36.centralizer_le
  unless declaration.toString == "Feit.DoubleCoverOriginalCentralizerR36.centralizer_le" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOriginalCentralizerR36.centralizer_eq_embedded_center
  unless declaration.toString == "Feit.DoubleCoverOriginalCentralizerR36.centralizer_eq_embedded_center" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverQuotientCentralizerR37.noninner_on_range
  unless declaration.toString == "Feit.DoubleCoverQuotientCentralizerR37.noninner_on_range" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverQuotientCentralizerR37.centralizer_eq_original_center
  unless declaration.toString == "Feit.DoubleCoverQuotientCentralizerR37.centralizer_eq_original_center" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOuterEvenR37.power_compatible
  unless declaration.toString == "Feit.DoubleCoverOuterEvenR37.power_compatible" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOuterEvenR37.original_outer_even
  unless declaration.toString == "Feit.DoubleCoverOuterEvenR37.original_outer_even" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.CoverTwoG24OuterTwentyFourR36.power_compatible
  unless declaration.toString == "Feit.CoverTwoG24OuterTwentyFourR36.power_compatible" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.CoverTwoG24OuterTwentyFourR36.original_outer24
  unless declaration.toString == "Feit.CoverTwoG24OuterTwentyFourR36.original_outer24" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverQuadraticPeriodR37.adjoin_le_of_period_square
  unless declaration.toString == "Feit.DoubleCoverQuadraticPeriodR37.adjoin_le_of_period_square" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.rightMap
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.rightMap" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOriginalAmbientR37.equivalence
  unless declaration.toString == "Feit.DoubleCoverOriginalAmbientR37.equivalence" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOriginalRealizationR37.conjugation_image_full
  unless declaration.toString == "Feit.DoubleCoverOriginalRealizationR37.conjugation_image_full" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.DoubleCoverOriginalRealizationR37.original_realization
  unless declaration.toString == "Feit.DoubleCoverOriginalRealizationR37.original_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.rightMap"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.rightMap
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.rightMap" do
    throwError "Exact private body name mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing private body declaration"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand
    (← `(set_option pp.deepTerms true in
          set_option pp.explicit false in
          set_option pp.fullNames true in
          set_option pp.funBinderTypes true in
          set_option pp.proofs false in
          set_option pp.all false in
          #print $target))
run_cmd do
  logInfo "FEIT_BODY_END _private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.rightMap"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal" do
    throwError "Exact private body name mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing private body declaration"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand
    (← `(set_option pp.deepTerms true in
          set_option pp.explicit false in
          set_option pp.fullNames true in
          set_option pp.funBinderTypes true in
          set_option pp.proofs false in
          set_option pp.all false in
          #print $target))
run_cmd do
  logInfo "FEIT_BODY_END _private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.DoubleCoverOriginalAmbientR37.equivalence"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.DoubleCoverOriginalAmbientR37.equivalence
run_cmd do
  logInfo "FEIT_BODY_END Feit.DoubleCoverOriginalAmbientR37.equivalence"
feit_assert_only_standard_axioms Feit.DoubleCoverAutomorphismCasesR36.automorphism_cases
feit_assert_only_standard_axioms Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_moved
feit_assert_only_standard_axioms Feit.DoubleCoverAutomorphismCasesR36.stabilizer_of_fixed
feit_assert_only_standard_axioms Feit.CoverTwoG24MovedOriginalR36.original_moved
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CoverTwoG24FixedOriginalR37 `Feit.CoverTwoG24FixedOriginalR37.same_line_matched
  unless declaration.toString == "_private.Feit.CoverTwoG24FixedOriginalR37.0.Feit.CoverTwoG24FixedOriginalR37.same_line_matched" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CoverTwoG24FixedOriginalR37.derived_element
feit_assert_only_standard_axioms Feit.CoverTwoG24FixedOriginalR37.original_fixed_from_derived_element
feit_assert_only_standard_axioms Feit.DoubleCoverOriginalAmbientR37.induced_square
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.generator_order_two
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.generator_order_two" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.generator_spans_right
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.generator_spans_right" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.right_cases
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.right_cases" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.rightMap_generator
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.rightMap_generator" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_apply
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_apply" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_inl
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_inl" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_generator
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_generator" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_injective
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal_surjective
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal_surjective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.DoubleCoverOriginalAmbientR37.equivalence_inl
feit_assert_only_standard_axioms Feit.DoubleCoverOriginalAmbientR37.equivalence_generator
feit_assert_only_standard_axioms Feit.DoubleCoverOriginalCentralizerR36.centralizer_le
feit_assert_only_standard_axioms Feit.DoubleCoverOriginalCentralizerR36.centralizer_eq_embedded_center
feit_assert_only_standard_axioms Feit.DoubleCoverQuotientCentralizerR37.noninner_on_range
feit_assert_only_standard_axioms Feit.DoubleCoverQuotientCentralizerR37.centralizer_eq_original_center
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOuterEvenR37 `Feit.DoubleCoverOuterEvenR37.carrier_proper
  unless declaration.toString == "_private.Feit.DoubleCoverOuterEvenR37.0.Feit.DoubleCoverOuterEvenR37.carrier_proper" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.DoubleCoverOuterEvenR37.power_compatible
feit_assert_only_standard_axioms Feit.DoubleCoverOuterEvenR37.original_outer_even
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CoverTwoG24OuterTwentyFourR36 `Feit.CoverTwoG24OuterTwentyFourR36.carrier_proper
  unless declaration.toString == "_private.Feit.CoverTwoG24OuterTwentyFourR36.0.Feit.CoverTwoG24OuterTwentyFourR36.carrier_proper" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CoverTwoG24OuterTwentyFourR36.power_compatible
feit_assert_only_standard_axioms Feit.CoverTwoG24OuterTwentyFourR36.original_outer24
feit_assert_only_standard_axioms Feit.DoubleCoverQuadraticPeriodR37.adjoin_le_of_period_square
feit_assert_only_standard_axioms Feit.DoubleCoverOriginalRealizationR37.conjugation_image_full
feit_assert_only_standard_axioms Feit.DoubleCoverOriginalRealizationR37.original_realization
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.rightMap
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.rightMap" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.DoubleCoverOriginalAmbientR37 `Feit.DoubleCoverOriginalAmbientR37.toOriginal
  unless declaration.toString == "_private.Feit.DoubleCoverOriginalAmbientR37.0.Feit.DoubleCoverOriginalAmbientR37.toOriginal" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.DoubleCoverOriginalAmbientR37.equivalence
feit_assert_module_axioms Feit.DoubleCoverAutomorphismCasesR36
feit_assert_module_axioms Feit.CoverTwoG24MovedOriginalR36
feit_assert_module_axioms Feit.CoverTwoG24FixedOriginalR37
feit_assert_module_axioms Feit.DoubleCoverOriginalAmbientR37
feit_assert_module_axioms Feit.DoubleCoverOriginalCentralizerR36
feit_assert_module_axioms Feit.DoubleCoverQuotientCentralizerR37
feit_assert_module_axioms Feit.DoubleCoverOuterEvenR37
feit_assert_module_axioms Feit.CoverTwoG24OuterTwentyFourR36
feit_assert_module_axioms Feit.DoubleCoverQuadraticPeriodR37
feit_assert_module_axioms Feit.DoubleCoverOriginalRealizationR37
