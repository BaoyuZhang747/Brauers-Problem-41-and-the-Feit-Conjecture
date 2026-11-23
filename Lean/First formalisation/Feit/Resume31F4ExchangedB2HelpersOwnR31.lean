import Feit.AxiomGate
import Feit.B2CentralBlockSwapR30
import Feit.B2ConstituentEnumerationR31
import Feit.B2RationalSplitModelInputR30
import Feit.B2SimpleGeneratorSwapR30
import Feit.F4MiddleLeviCharacterInertiaR30
import Feit.F4MiddleLeviExceptionalSupportR30
import Feit.F4MiddleLeviRationalGeneratorR30
import Feit.F4MiddleLeviRationalSourceR30
import Feit.F4MiddleLeviRationalTransportR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.B2CentralBlockSwapR30.columnAction_apply
  unless declaration.toString == "Feit.B2CentralBlockSwapR30.columnAction_apply" do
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
  let declaration := `Feit.B2CentralBlockSwapR30.column_nontrivial
  unless declaration.toString == "Feit.B2CentralBlockSwapR30.column_nontrivial" do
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
  let declaration := `Feit.B2CentralBlockSwapR30.columnAction_surjective
  unless declaration.toString == "Feit.B2CentralBlockSwapR30.columnAction_surjective" do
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
  let declaration := `Feit.B2CentralBlockSwapR30.column_simple
  unless declaration.toString == "Feit.B2CentralBlockSwapR30.column_simple" do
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
  let declaration := `Feit.B2CentralBlockSwapR30.column_has_label
  unless declaration.toString == "Feit.B2CentralBlockSwapR30.column_has_label" do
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
  let declaration := `Feit.B2CentralBlockSwapR30.centralBlock_mulVec
  unless declaration.toString == "Feit.B2CentralBlockSwapR30.centralBlock_mulVec" do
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
  let declaration := `Feit.B2CentralBlockSwapR30.twisted_centralBlock_mulVec
  unless declaration.toString == "Feit.B2CentralBlockSwapR30.twisted_centralBlock_mulVec" do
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
  let declaration := `Feit.B2CentralBlockSwapR30.centralBlock_swap
  unless declaration.toString == "Feit.B2CentralBlockSwapR30.centralBlock_swap" do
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
  let declaration := `Feit.B2ConstituentEnumerationR31.exists_character
  unless declaration.toString == "Feit.B2ConstituentEnumerationR31.exists_character" do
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
  let declaration := `Feit.B2ConstituentEnumerationR31.range_occurs
  unless declaration.toString == "Feit.B2ConstituentEnumerationR31.range_occurs" do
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
  let declaration := `Feit.B2ConstituentEnumerationR31.exists_labels
  unless declaration.toString == "Feit.B2ConstituentEnumerationR31.exists_labels" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.split_generator_values
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.split_generator_values" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.swapLabel_square
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.swapLabel_square" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.column_finrank
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.column_finrank" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.scalarValue_injective
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.scalarValue_injective" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.existsUnique_simple_label
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.existsUnique_simple_label" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.B2SimpleGeneratorSwapR30 `Feit.B2SimpleGeneratorSwapR30.scalar_action
  unless declaration.toString == "_private.Feit.B2SimpleGeneratorSwapR30.0.Feit.B2SimpleGeneratorSwapR30.scalar_action" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.simple_pullback
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.simple_pullback" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.twisted_label_unique
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.twisted_label_unique" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.twisted_label_exists
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.twisted_label_exists" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.fixed_iff_label_fixed
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.fixed_iff_label_fixed" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.scalar_fixed_iff
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.scalar_fixed_iff" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.two_dimensional_fixed
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.two_dimensional_fixed" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.mixed_scalar_exchanged
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.mixed_scalar_exchanged" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviCharacterInertiaR30 `Feit.F4MiddleLeviCharacterInertiaR30.normal_compatible
  unless declaration.toString == "_private.Feit.F4MiddleLeviCharacterInertiaR30.0.Feit.F4MiddleLeviCharacterInertiaR30.normal_compatible" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviCharacterInertiaR30 `Feit.F4MiddleLeviCharacterInertiaR30.generator_compatible
  unless declaration.toString == "_private.Feit.F4MiddleLeviCharacterInertiaR30.0.Feit.F4MiddleLeviCharacterInertiaR30.generator_compatible" do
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
  let declaration := `Feit.F4MiddleLeviCharacterInertiaR30.original_label_action
  unless declaration.toString == "Feit.F4MiddleLeviCharacterInertiaR30.original_label_action" do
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
  let declaration := `Feit.F4MiddleLeviCharacterInertiaR30.original_character_fixed_iff
  unless declaration.toString == "Feit.F4MiddleLeviCharacterInertiaR30.original_character_fixed_iff" do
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
  let declaration := `Feit.F4MiddleLeviCharacterInertiaR30.mixed_fixed_iff_field
  unless declaration.toString == "Feit.F4MiddleLeviCharacterInertiaR30.mixed_fixed_iff_field" do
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
  let declaration := `Feit.F4MiddleLeviCharacterInertiaR30.mixed_stabilizer
  unless declaration.toString == "Feit.F4MiddleLeviCharacterInertiaR30.mixed_stabilizer" do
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
  let declaration := `Feit.F4MiddleLeviCharacterInertiaR30.mixed_action_image
  unless declaration.toString == "Feit.F4MiddleLeviCharacterInertiaR30.mixed_action_image" do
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
  let declaration := `Feit.F4MiddleLeviExceptionalSupportR30.normalized_supported_transport
  unless declaration.toString == "Feit.F4MiddleLeviExceptionalSupportR30.normalized_supported_transport" do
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
  let declaration := `Feit.F4MiddleLeviRationalGeneratorR30.exists_same_rational_generator
  unless declaration.toString == "Feit.F4MiddleLeviRationalGeneratorR30.exists_same_rational_generator" do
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
  let declaration := `Feit.F4MiddleLeviRationalSourceR30.exists_source_intertwiner
  unless declaration.toString == "Feit.F4MiddleLeviRationalSourceR30.exists_source_intertwiner" do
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
  let declaration := `Feit.F4MiddleLeviRationalSourceR30.original_projection_covariance
  unless declaration.toString == "Feit.F4MiddleLeviRationalSourceR30.original_projection_covariance" do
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
  let declaration := `Feit.F4MiddleLeviRationalSourceR30.exists_original_inflated_intertwiner
  unless declaration.toString == "Feit.F4MiddleLeviRationalSourceR30.exists_original_inflated_intertwiner" do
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
  let declaration := `Feit.F4MiddleLeviRationalTransportR31.comparison_reflects
  unless declaration.toString == "Feit.F4MiddleLeviRationalTransportR31.comparison_reflects" do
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
  let declaration := `Feit.F4MiddleLeviRationalTransportR31.source_model_commutes
  unless declaration.toString == "Feit.F4MiddleLeviRationalTransportR31.source_model_commutes" do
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
  let declaration := `Feit.F4MiddleLeviRationalTransportR31.transport_natural
  unless declaration.toString == "Feit.F4MiddleLeviRationalTransportR31.transport_natural" do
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
  let declaration := `Feit.F4MiddleLeviRationalTransportR31.transport_conjugate
  unless declaration.toString == "Feit.F4MiddleLeviRationalTransportR31.transport_conjugate" do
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
  let declaration := `Feit.F4MiddleLeviRationalTransportR31.transport_inverse_conjugate
  unless declaration.toString == "Feit.F4MiddleLeviRationalTransportR31.transport_inverse_conjugate" do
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
  let declaration := `Feit.F4MiddleLeviRationalTransportR31.commutant_conjugate
  unless declaration.toString == "Feit.F4MiddleLeviRationalTransportR31.commutant_conjugate" do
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
  let declaration := `Feit.F4MiddleLeviRationalTransportR31.conjugate_reflects
  unless declaration.toString == "Feit.F4MiddleLeviRationalTransportR31.conjugate_reflects" do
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
  let declaration := `Feit.F4MiddleLeviRationalTransportR31.original_inflated_covariance
  unless declaration.toString == "Feit.F4MiddleLeviRationalTransportR31.original_inflated_covariance" do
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
  let declaration := `Feit.B2CentralBlockSwapR30.columnAction
  unless declaration.toString == "Feit.B2CentralBlockSwapR30.columnAction" do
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
  let declaration := `Feit.B2CentralBlockSwapR30.centralBlock
  unless declaration.toString == "Feit.B2CentralBlockSwapR30.centralBlock" do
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
  let declaration := `Feit.B2ConstituentEnumerationR31.coordinate
  unless declaration.toString == "Feit.B2ConstituentEnumerationR31.coordinate" do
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
  let declaration := `Feit.B2ConstituentEnumerationR31.decomposition
  unless declaration.toString == "Feit.B2ConstituentEnumerationR31.decomposition" do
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
  let declaration := `Feit.B2ConstituentEnumerationR31.blockRepresentation
  unless declaration.toString == "Feit.B2ConstituentEnumerationR31.blockRepresentation" do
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
  let declaration := `Feit.B2RationalSplitModelInputR30.Label
  unless declaration.toString == "Feit.B2RationalSplitModelInputR30.Label" do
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
  let declaration := `Feit.B2RationalSplitModelInputR30.size
  unless declaration.toString == "Feit.B2RationalSplitModelInputR30.size" do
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
  let declaration := `Feit.B2RationalSplitModelInputR30.Hecke
  unless declaration.toString == "Feit.B2RationalSplitModelInputR30.Hecke" do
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
  let declaration := `Feit.B2RationalSplitModelInputR30.Model
  unless declaration.toString == "Feit.B2RationalSplitModelInputR30.Model" do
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
  let declaration := `Feit.B2RationalSplitModelInputR30.scalarValue
  unless declaration.toString == "Feit.B2RationalSplitModelInputR30.scalarValue" do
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
  let declaration := `Feit.B2RationalSplitModelInputR30.Input
  unless declaration.toString == "Feit.B2RationalSplitModelInputR30.Input" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.Index
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.Index" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.Column
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.Column" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.split
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.split" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.gen
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.gen" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.swapLabel
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.swapLabel" do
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
  let declaration := `Feit.B2SimpleGeneratorSwapR30.HasLabel
  unless declaration.toString == "Feit.B2SimpleGeneratorSwapR30.HasLabel" do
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
  let declaration := `Feit.F4MiddleLeviCharacterInertiaR30.labelAction
  unless declaration.toString == "Feit.F4MiddleLeviCharacterInertiaR30.labelAction" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviCharacterInertiaR30 `Feit.F4MiddleLeviCharacterInertiaR30.compatible
  unless declaration.toString == "_private.Feit.F4MiddleLeviCharacterInertiaR30.0.Feit.F4MiddleLeviCharacterInertiaR30.compatible" do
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
  for moduleName in #[`Feit.B2CentralBlockSwapR30, `Feit.B2ConstituentEnumerationR31, `Feit.B2RationalSplitModelInputR30, `Feit.B2SimpleGeneratorSwapR30, `Feit.F4MiddleLeviCharacterInertiaR30, `Feit.F4MiddleLeviExceptionalSupportR30, `Feit.F4MiddleLeviRationalGeneratorR30, `Feit.F4MiddleLeviRationalSourceR30, `Feit.F4MiddleLeviRationalTransportR31] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.B2CentralBlockSwapR30.columnAction_apply
feit_assert_no_direct_conclusion_hypothesis Feit.B2CentralBlockSwapR30.column_nontrivial
feit_assert_no_direct_conclusion_hypothesis Feit.B2CentralBlockSwapR30.columnAction_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.B2CentralBlockSwapR30.column_simple
feit_assert_no_direct_conclusion_hypothesis Feit.B2CentralBlockSwapR30.column_has_label
feit_assert_no_direct_conclusion_hypothesis Feit.B2CentralBlockSwapR30.centralBlock_mulVec
feit_assert_no_direct_conclusion_hypothesis Feit.B2CentralBlockSwapR30.twisted_centralBlock_mulVec
feit_assert_no_direct_conclusion_hypothesis Feit.B2CentralBlockSwapR30.centralBlock_swap
feit_assert_no_direct_conclusion_hypothesis Feit.B2ConstituentEnumerationR31.exists_character
feit_assert_no_direct_conclusion_hypothesis Feit.B2ConstituentEnumerationR31.range_occurs
feit_assert_no_direct_conclusion_hypothesis Feit.B2ConstituentEnumerationR31.exists_labels
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.split_generator_values
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.swapLabel_square
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.column_finrank
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.scalarValue_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.existsUnique_simple_label
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.B2SimpleGeneratorSwapR30 `Feit.B2SimpleGeneratorSwapR30.scalar_action
  unless declaration.toString == "_private.Feit.B2SimpleGeneratorSwapR30.0.Feit.B2SimpleGeneratorSwapR30.scalar_action" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.simple_pullback
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.twisted_label_unique
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.twisted_label_exists
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.fixed_iff_label_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.scalar_fixed_iff
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.two_dimensional_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B2SimpleGeneratorSwapR30.mixed_scalar_exchanged
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviCharacterInertiaR30 `Feit.F4MiddleLeviCharacterInertiaR30.normal_compatible
  unless declaration.toString == "_private.Feit.F4MiddleLeviCharacterInertiaR30.0.Feit.F4MiddleLeviCharacterInertiaR30.normal_compatible" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviCharacterInertiaR30 `Feit.F4MiddleLeviCharacterInertiaR30.generator_compatible
  unless declaration.toString == "_private.Feit.F4MiddleLeviCharacterInertiaR30.0.Feit.F4MiddleLeviCharacterInertiaR30.generator_compatible" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviCharacterInertiaR30.original_label_action
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviCharacterInertiaR30.original_character_fixed_iff
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviCharacterInertiaR30.mixed_fixed_iff_field
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviCharacterInertiaR30.mixed_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviCharacterInertiaR30.mixed_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviExceptionalSupportR30.normalized_supported_transport
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalGeneratorR30.exists_same_rational_generator
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalSourceR30.exists_source_intertwiner
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalSourceR30.original_projection_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalSourceR30.exists_original_inflated_intertwiner
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalTransportR31.comparison_reflects
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalTransportR31.source_model_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalTransportR31.transport_natural
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalTransportR31.transport_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalTransportR31.transport_inverse_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalTransportR31.commutant_conjugate
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalTransportR31.conjugate_reflects
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviRationalTransportR31.original_inflated_covariance
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.B2RationalSplitModelInputR30.Input"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.B2RationalSplitModelInputR30.Input
run_cmd do
  logInfo "FEIT_BODY_END Feit.B2RationalSplitModelInputR30.Input"
feit_assert_only_standard_axioms Feit.B2CentralBlockSwapR30.columnAction_apply
feit_assert_only_standard_axioms Feit.B2CentralBlockSwapR30.column_nontrivial
feit_assert_only_standard_axioms Feit.B2CentralBlockSwapR30.columnAction_surjective
feit_assert_only_standard_axioms Feit.B2CentralBlockSwapR30.column_simple
feit_assert_only_standard_axioms Feit.B2CentralBlockSwapR30.column_has_label
feit_assert_only_standard_axioms Feit.B2CentralBlockSwapR30.centralBlock_mulVec
feit_assert_only_standard_axioms Feit.B2CentralBlockSwapR30.twisted_centralBlock_mulVec
feit_assert_only_standard_axioms Feit.B2CentralBlockSwapR30.centralBlock_swap
feit_assert_only_standard_axioms Feit.B2ConstituentEnumerationR31.exists_character
feit_assert_only_standard_axioms Feit.B2ConstituentEnumerationR31.range_occurs
feit_assert_only_standard_axioms Feit.B2ConstituentEnumerationR31.exists_labels
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.split_generator_values
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.swapLabel_square
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.column_finrank
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.scalarValue_injective
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.existsUnique_simple_label
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.B2SimpleGeneratorSwapR30 `Feit.B2SimpleGeneratorSwapR30.scalar_action
  unless declaration.toString == "_private.Feit.B2SimpleGeneratorSwapR30.0.Feit.B2SimpleGeneratorSwapR30.scalar_action" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.simple_pullback
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.twisted_label_unique
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.twisted_label_exists
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.fixed_iff_label_fixed
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.scalar_fixed_iff
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.two_dimensional_fixed
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.mixed_scalar_exchanged
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviCharacterInertiaR30 `Feit.F4MiddleLeviCharacterInertiaR30.normal_compatible
  unless declaration.toString == "_private.Feit.F4MiddleLeviCharacterInertiaR30.0.Feit.F4MiddleLeviCharacterInertiaR30.normal_compatible" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviCharacterInertiaR30 `Feit.F4MiddleLeviCharacterInertiaR30.generator_compatible
  unless declaration.toString == "_private.Feit.F4MiddleLeviCharacterInertiaR30.0.Feit.F4MiddleLeviCharacterInertiaR30.generator_compatible" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4MiddleLeviCharacterInertiaR30.original_label_action
feit_assert_only_standard_axioms Feit.F4MiddleLeviCharacterInertiaR30.original_character_fixed_iff
feit_assert_only_standard_axioms Feit.F4MiddleLeviCharacterInertiaR30.mixed_fixed_iff_field
feit_assert_only_standard_axioms Feit.F4MiddleLeviCharacterInertiaR30.mixed_stabilizer
feit_assert_only_standard_axioms Feit.F4MiddleLeviCharacterInertiaR30.mixed_action_image
feit_assert_only_standard_axioms Feit.F4MiddleLeviExceptionalSupportR30.normalized_supported_transport
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalGeneratorR30.exists_same_rational_generator
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalSourceR30.exists_source_intertwiner
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalSourceR30.original_projection_covariance
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalSourceR30.exists_original_inflated_intertwiner
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalTransportR31.comparison_reflects
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalTransportR31.source_model_commutes
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalTransportR31.transport_natural
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalTransportR31.transport_conjugate
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalTransportR31.transport_inverse_conjugate
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalTransportR31.commutant_conjugate
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalTransportR31.conjugate_reflects
feit_assert_only_standard_axioms Feit.F4MiddleLeviRationalTransportR31.original_inflated_covariance
feit_assert_only_standard_axioms Feit.B2CentralBlockSwapR30.columnAction
feit_assert_only_standard_axioms Feit.B2CentralBlockSwapR30.centralBlock
feit_assert_only_standard_axioms Feit.B2ConstituentEnumerationR31.coordinate
feit_assert_only_standard_axioms Feit.B2ConstituentEnumerationR31.decomposition
feit_assert_only_standard_axioms Feit.B2ConstituentEnumerationR31.blockRepresentation
feit_assert_only_standard_axioms Feit.B2RationalSplitModelInputR30.Label
feit_assert_only_standard_axioms Feit.B2RationalSplitModelInputR30.size
feit_assert_only_standard_axioms Feit.B2RationalSplitModelInputR30.Hecke
feit_assert_only_standard_axioms Feit.B2RationalSplitModelInputR30.Model
feit_assert_only_standard_axioms Feit.B2RationalSplitModelInputR30.scalarValue
feit_assert_only_standard_axioms Feit.B2RationalSplitModelInputR30.Input
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.Index
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.Column
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.split
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.gen
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.swapLabel
feit_assert_only_standard_axioms Feit.B2SimpleGeneratorSwapR30.HasLabel
feit_assert_only_standard_axioms Feit.F4MiddleLeviCharacterInertiaR30.labelAction
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviCharacterInertiaR30 `Feit.F4MiddleLeviCharacterInertiaR30.compatible
  unless declaration.toString == "_private.Feit.F4MiddleLeviCharacterInertiaR30.0.Feit.F4MiddleLeviCharacterInertiaR30.compatible" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_module_axioms Feit.B2CentralBlockSwapR30
feit_assert_module_axioms Feit.B2ConstituentEnumerationR31
feit_assert_module_axioms Feit.B2RationalSplitModelInputR30
feit_assert_module_axioms Feit.B2SimpleGeneratorSwapR30
feit_assert_module_axioms Feit.F4MiddleLeviCharacterInertiaR30
feit_assert_module_axioms Feit.F4MiddleLeviExceptionalSupportR30
feit_assert_module_axioms Feit.F4MiddleLeviRationalGeneratorR30
feit_assert_module_axioms Feit.F4MiddleLeviRationalSourceR30
feit_assert_module_axioms Feit.F4MiddleLeviRationalTransportR31
