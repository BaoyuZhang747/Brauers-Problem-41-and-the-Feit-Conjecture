import Feit.AxiomGate
import Feit.G2OriginalSelectedAmbientR31
import Feit.F4MiddleLeviFixedPairGeometryR31
import Feit.F4MiddleLeviHeckeEquivarianceR30
import Feit.B2ConstituentCharacterSwapR31
import Feit.G2QuadraticBorelInductionR31
import Feit.G2BorelOriginalInducedTraceR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.G2OriginalSelectedAmbientR31.inclusion_injective
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.inclusion_injective" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.inclusion_inl
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.inclusion_inl" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.mem_powerSubgroup
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.mem_powerSubgroup" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.action_power
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.action_power" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.character_value_outer
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.character_value_outer" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.centralizer_eq_bot
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.centralizer_eq_bot" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.selected_positive
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.selected_positive" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.selected_fixed
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.selected_fixed" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.fixed_iff_selected
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.fixed_iff_selected" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.selected_stabilizer
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.selected_stabilizer" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.selected_action_image
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.selected_action_image" do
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
  let declaration := `Feit.F4MiddleLeviFixedPairGeometryR31.parabolic_lt_top_of_pairStabilizes
  unless declaration.toString == "Feit.F4MiddleLeviFixedPairGeometryR31.parabolic_lt_top_of_pairStabilizes" do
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
  let declaration := `Feit.F4MiddleLeviFixedPairGeometryR31.center_eq_bot
  unless declaration.toString == "Feit.F4MiddleLeviFixedPairGeometryR31.center_eq_bot" do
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
  let declaration := `Feit.F4MiddleLeviFixedPairGeometryR31.square_outer_inf_inner_eq_bot
  unless declaration.toString == "Feit.F4MiddleLeviFixedPairGeometryR31.square_outer_inf_inner_eq_bot" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviHeckeEquivarianceR30 `Feit.F4MiddleLeviHeckeEquivarianceR30.matrix_rev
  unless declaration.toString == "_private.Feit.F4MiddleLeviHeckeEquivarianceR30.0.Feit.F4MiddleLeviHeckeEquivarianceR30.matrix_rev" do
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
  let declaration := `Feit.F4MiddleLeviHeckeEquivarianceR30.diagram_generator
  unless declaration.toString == "Feit.F4MiddleLeviHeckeEquivarianceR30.diagram_generator" do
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
  let declaration := `Feit.F4MiddleLeviHeckeEquivarianceR30.original_hecke_equivariance
  unless declaration.toString == "Feit.F4MiddleLeviHeckeEquivarianceR30.original_hecke_equivariance" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.B2ConstituentCharacterSwapR31 `Feit.B2ConstituentCharacterSwapR31.character_pullback_of_projector_conjugation
  unless declaration.toString == "_private.Feit.B2ConstituentCharacterSwapR31.0.Feit.B2ConstituentCharacterSwapR31.character_pullback_of_projector_conjugation" do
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
  let declaration := `Feit.B2ConstituentCharacterSwapR31.central_component_eq
  unless declaration.toString == "Feit.B2ConstituentCharacterSwapR31.central_component_eq" do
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
  let declaration := `Feit.B2ConstituentCharacterSwapR31.characters_swap
  unless declaration.toString == "Feit.B2ConstituentCharacterSwapR31.characters_swap" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.rangeEquiv_val
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.rangeEquiv_val" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.normalIntersectionEquiv_val
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.normalIntersectionEquiv_val" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.rangeCharacter_equiv
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.rangeCharacter_equiv" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.intersection_character
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.intersection_character" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.rangeCharacter_rational
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.rangeCharacter_rational" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.factor
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.factor" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.induced_character
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.induced_character" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.induced_rational
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.induced_rational" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.normal_character
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.normal_character" do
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
  let declaration := `Feit.G2BorelOriginalInducedTraceR31.normal_membership
  unless declaration.toString == "Feit.G2BorelOriginalInducedTraceR31.normal_membership" do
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
  let declaration := `Feit.G2BorelOriginalInducedTraceR31.original_character
  unless declaration.toString == "Feit.G2BorelOriginalInducedTraceR31.original_character" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.automorphismInclusion
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.automorphismInclusion" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.inclusion
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.inclusion" do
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
  let declaration := `Feit.G2OriginalSelectedAmbientR31.powerSubgroup
  unless declaration.toString == "Feit.G2OriginalSelectedAmbientR31.powerSubgroup" do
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
  let declaration := `Feit.F4MiddleLeviHeckeEquivarianceR30.diagram
  unless declaration.toString == "Feit.F4MiddleLeviHeckeEquivarianceR30.diagram" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviHeckeEquivarianceR30 `Feit.F4MiddleLeviHeckeEquivarianceR30.endEmbedding
  unless declaration.toString == "_private.Feit.F4MiddleLeviHeckeEquivarianceR30.0.Feit.F4MiddleLeviHeckeEquivarianceR30.endEmbedding" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.inducingSubgroup
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.inducingSubgroup" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.rangeEquiv
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.rangeEquiv" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.normalIntersectionEquiv
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.normalIntersectionEquiv" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.rangeCharacter
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.rangeCharacter" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.Space
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.Space" do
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
  let declaration := `Feit.G2QuadraticBorelInductionR31.induced
  unless declaration.toString == "Feit.G2QuadraticBorelInductionR31.induced" do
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
  for moduleName in #[`Feit.G2OriginalSelectedAmbientR31, `Feit.F4MiddleLeviFixedPairGeometryR31, `Feit.F4MiddleLeviHeckeEquivarianceR30, `Feit.B2ConstituentCharacterSwapR31, `Feit.G2QuadraticBorelInductionR31, `Feit.G2BorelOriginalInducedTraceR31] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.inclusion_injective
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.inclusion_inl
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.mem_powerSubgroup
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.action_power
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.character_value_outer
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.centralizer_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.selected_positive
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.selected_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.fixed_iff_selected
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.selected_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalSelectedAmbientR31.selected_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviFixedPairGeometryR31.parabolic_lt_top_of_pairStabilizes
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviFixedPairGeometryR31.center_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviFixedPairGeometryR31.square_outer_inf_inner_eq_bot
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviHeckeEquivarianceR30 `Feit.F4MiddleLeviHeckeEquivarianceR30.matrix_rev
  unless declaration.toString == "_private.Feit.F4MiddleLeviHeckeEquivarianceR30.0.Feit.F4MiddleLeviHeckeEquivarianceR30.matrix_rev" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviHeckeEquivarianceR30.diagram_generator
feit_assert_no_direct_conclusion_hypothesis Feit.F4MiddleLeviHeckeEquivarianceR30.original_hecke_equivariance
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.B2ConstituentCharacterSwapR31 `Feit.B2ConstituentCharacterSwapR31.character_pullback_of_projector_conjugation
  unless declaration.toString == "_private.Feit.B2ConstituentCharacterSwapR31.0.Feit.B2ConstituentCharacterSwapR31.character_pullback_of_projector_conjugation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.B2ConstituentCharacterSwapR31.central_component_eq
feit_assert_no_direct_conclusion_hypothesis Feit.B2ConstituentCharacterSwapR31.characters_swap
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelInductionR31.rangeEquiv_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelInductionR31.normalIntersectionEquiv_val
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelInductionR31.rangeCharacter_equiv
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelInductionR31.intersection_character
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelInductionR31.rangeCharacter_rational
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelInductionR31.factor
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelInductionR31.induced_character
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelInductionR31.induced_rational
feit_assert_no_direct_conclusion_hypothesis Feit.G2QuadraticBorelInductionR31.normal_character
feit_assert_no_direct_conclusion_hypothesis Feit.G2BorelOriginalInducedTraceR31.normal_membership
feit_assert_no_direct_conclusion_hypothesis Feit.G2BorelOriginalInducedTraceR31.original_character
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.inclusion_injective
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.inclusion_inl
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.mem_powerSubgroup
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.action_power
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.character_value_outer
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.centralizer_eq_bot
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.selected_positive
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.selected_fixed
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.fixed_iff_selected
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.selected_stabilizer
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.selected_action_image
feit_assert_only_standard_axioms Feit.F4MiddleLeviFixedPairGeometryR31.parabolic_lt_top_of_pairStabilizes
feit_assert_only_standard_axioms Feit.F4MiddleLeviFixedPairGeometryR31.center_eq_bot
feit_assert_only_standard_axioms Feit.F4MiddleLeviFixedPairGeometryR31.square_outer_inf_inner_eq_bot
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviHeckeEquivarianceR30 `Feit.F4MiddleLeviHeckeEquivarianceR30.matrix_rev
  unless declaration.toString == "_private.Feit.F4MiddleLeviHeckeEquivarianceR30.0.Feit.F4MiddleLeviHeckeEquivarianceR30.matrix_rev" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4MiddleLeviHeckeEquivarianceR30.diagram_generator
feit_assert_only_standard_axioms Feit.F4MiddleLeviHeckeEquivarianceR30.original_hecke_equivariance
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.B2ConstituentCharacterSwapR31 `Feit.B2ConstituentCharacterSwapR31.character_pullback_of_projector_conjugation
  unless declaration.toString == "_private.Feit.B2ConstituentCharacterSwapR31.0.Feit.B2ConstituentCharacterSwapR31.character_pullback_of_projector_conjugation" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.B2ConstituentCharacterSwapR31.central_component_eq
feit_assert_only_standard_axioms Feit.B2ConstituentCharacterSwapR31.characters_swap
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.rangeEquiv_val
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.normalIntersectionEquiv_val
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.rangeCharacter_equiv
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.intersection_character
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.rangeCharacter_rational
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.factor
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.induced_character
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.induced_rational
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.normal_character
feit_assert_only_standard_axioms Feit.G2BorelOriginalInducedTraceR31.normal_membership
feit_assert_only_standard_axioms Feit.G2BorelOriginalInducedTraceR31.original_character
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.automorphismInclusion
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.inclusion
feit_assert_only_standard_axioms Feit.G2OriginalSelectedAmbientR31.powerSubgroup
feit_assert_only_standard_axioms Feit.F4MiddleLeviHeckeEquivarianceR30.diagram
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4MiddleLeviHeckeEquivarianceR30 `Feit.F4MiddleLeviHeckeEquivarianceR30.endEmbedding
  unless declaration.toString == "_private.Feit.F4MiddleLeviHeckeEquivarianceR30.0.Feit.F4MiddleLeviHeckeEquivarianceR30.endEmbedding" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.inducingSubgroup
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.rangeEquiv
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.normalIntersectionEquiv
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.rangeCharacter
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.Space
feit_assert_only_standard_axioms Feit.G2QuadraticBorelInductionR31.induced
feit_assert_module_axioms Feit.G2OriginalSelectedAmbientR31
feit_assert_module_axioms Feit.F4MiddleLeviFixedPairGeometryR31
feit_assert_module_axioms Feit.F4MiddleLeviHeckeEquivarianceR30
feit_assert_module_axioms Feit.B2ConstituentCharacterSwapR31
feit_assert_module_axioms Feit.G2QuadraticBorelInductionR31
feit_assert_module_axioms Feit.G2BorelOriginalInducedTraceR31
