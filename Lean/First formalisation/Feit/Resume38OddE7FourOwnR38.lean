import Feit.AxiomGate
import Feit.E7OriginalProductLineR38
import Feit.E7OriginalTorusLiftR38
import Feit.OuterSemidirectCentralizerR38
import Feit.SourceE7InnerFieldCarrierR38

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.pairMap_injective
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap_injective" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.pairMap_center
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap_center" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap_injective
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap_injective" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap_center
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap_center" do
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
  let declaration := `Feit.E7OriginalProductLineR38.centralProduct_injective
  unless declaration.toString == "Feit.E7OriginalProductLineR38.centralProduct_injective" do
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
  let declaration := `Feit.E7OriginalProductLineR38.centralProduct_proper
  unless declaration.toString == "Feit.E7OriginalProductLineR38.centralProduct_proper" do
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
  let declaration := `Feit.E7OriginalProductLineR38.subgroup_generator
  unless declaration.toString == "Feit.E7OriginalProductLineR38.subgroup_generator" do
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
  let declaration := `Feit.E7OriginalProductLineR38.original_product_line
  unless declaration.toString == "Feit.E7OriginalProductLineR38.original_product_line" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap_powers
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap_powers" do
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
  let declaration := `Feit.E7OriginalProductLineR38.centralProduct_powers
  unless declaration.toString == "Feit.E7OriginalProductLineR38.centralProduct_powers" do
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
  let declaration := `Feit.E7OriginalTorusLiftR38.original_torus_lift
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.original_torus_lift" do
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
  let declaration := `Feit.E7OriginalTorusLiftR38.torusImage_commutative
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.torusImage_commutative" do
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
  let declaration := `Feit.E7OriginalTorusLiftR38.torusImage_centralizes
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.torusImage_centralizes" do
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
  let declaration := `Feit.E7OriginalTorusLiftR38.torusImage_stable
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.torusImage_stable" do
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
  let declaration := `Feit.E7OriginalTorusLiftR38.torusImage_lang
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.torusImage_lang" do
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
  let declaration := `Feit.E7OriginalTorusLiftR38.prime_matrix_fixed
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.prime_matrix_fixed" do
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
  let declaration := `Feit.OuterSemidirectCentralizerR38.centralizer_normal
  unless declaration.toString == "Feit.OuterSemidirectCentralizerR38.centralizer_normal" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.automorphism_fixes_center
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.automorphism_fixes_center" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.ambientProduct_injective
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct_injective" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.ambientProduct_proper
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct_proper" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.complement
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.complement" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.fieldGenerator_order
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.fieldGenerator_order" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.standardUnit_primitive
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.standardUnit_primitive" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.outer_action_of_surjective_quotient
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.outer_action_of_surjective_quotient" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.torusOrder_coprime
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.torusOrder_coprime" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.matching_from_same_torus
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.matching_from_same_torus" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.torusOrder_neZero
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.torusOrder_neZero" do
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
  let declaration := `Feit.SourceE7InnerFieldCarrierR38.original_inner_field
  unless declaration.toString == "Feit.SourceE7InnerFieldCarrierR38.original_inner_field" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.pairMap
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap" do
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
  let declaration := `Feit.E7OriginalProductLineR38.Factors
  unless declaration.toString == "Feit.E7OriginalProductLineR38.Factors" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap" do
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
  let declaration := `Feit.E7OriginalProductLineR38.centralProduct
  unless declaration.toString == "Feit.E7OriginalProductLineR38.centralProduct" do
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
  let declaration := `Feit.E7OriginalProductLineR38.torusGenerator
  unless declaration.toString == "Feit.E7OriginalProductLineR38.torusGenerator" do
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
  let declaration := `Feit.E7OriginalProductLineR38.unipotentGenerator
  unless declaration.toString == "Feit.E7OriginalProductLineR38.unipotentGenerator" do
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
  let declaration := `Feit.E7OriginalTorusLiftR38.torusImageMap
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.torusImageMap" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.centralInl
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.centralInl" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.ambientProduct
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.productTorus
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productTorus" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.productUnipotent
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productUnipotent" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.fieldGenerator
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.fieldGenerator" do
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
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.standardUnit
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.standardUnit" do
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
  for moduleName in #[`Feit.E7OriginalProductLineR38, `Feit.E7OriginalTorusLiftR38, `Feit.OuterSemidirectCentralizerR38, `Feit.SourceE7InnerFieldCarrierR38] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.pairMap_injective
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.pairMap_center
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap_center" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap_injective
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap_center
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap_center" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalProductLineR38.centralProduct_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalProductLineR38.centralProduct_proper
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalProductLineR38.subgroup_generator
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalProductLineR38.original_product_line
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap_powers
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap_powers" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalProductLineR38.centralProduct_powers
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalTorusLiftR38.original_torus_lift
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalTorusLiftR38.torusImage_commutative
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalTorusLiftR38.torusImage_centralizes
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalTorusLiftR38.torusImage_stable
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalTorusLiftR38.torusImage_lang
feit_assert_no_direct_conclusion_hypothesis Feit.E7OriginalTorusLiftR38.prime_matrix_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.OuterSemidirectCentralizerR38.centralizer_normal
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.automorphism_fixes_center
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.automorphism_fixes_center" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.ambientProduct_injective
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.ambientProduct_proper
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct_proper" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.complement
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.complement" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.fieldGenerator_order
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.fieldGenerator_order" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.standardUnit_primitive
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.standardUnit_primitive" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.outer_action_of_surjective_quotient
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.outer_action_of_surjective_quotient" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.torusOrder_coprime
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.torusOrder_coprime" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.matching_from_same_torus
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.matching_from_same_torus" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.torusOrder_neZero
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.torusOrder_neZero" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.SourceE7InnerFieldCarrierR38.original_inner_field
run_cmd do
  let declaration := `Feit.E7OriginalProductLineR38.centralProduct_injective
  unless declaration.toString == "Feit.E7OriginalProductLineR38.centralProduct_injective" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalProductLineR38.centralProduct_proper
  unless declaration.toString == "Feit.E7OriginalProductLineR38.centralProduct_proper" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalProductLineR38.subgroup_generator
  unless declaration.toString == "Feit.E7OriginalProductLineR38.subgroup_generator" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalProductLineR38.original_product_line
  unless declaration.toString == "Feit.E7OriginalProductLineR38.original_product_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalProductLineR38.centralProduct_powers
  unless declaration.toString == "Feit.E7OriginalProductLineR38.centralProduct_powers" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalTorusLiftR38.original_torus_lift
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.original_torus_lift" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalTorusLiftR38.torusImage_commutative
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.torusImage_commutative" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalTorusLiftR38.torusImage_centralizes
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.torusImage_centralizes" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalTorusLiftR38.torusImage_stable
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.torusImage_stable" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalTorusLiftR38.torusImage_lang
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.torusImage_lang" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalTorusLiftR38.prime_matrix_fixed
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.prime_matrix_fixed" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.OuterSemidirectCentralizerR38.centralizer_normal
  unless declaration.toString == "Feit.OuterSemidirectCentralizerR38.centralizer_normal" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.SourceE7InnerFieldCarrierR38.original_inner_field
  unless declaration.toString == "Feit.SourceE7InnerFieldCarrierR38.original_inner_field" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.pairMap
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalProductLineR38.Factors
  unless declaration.toString == "Feit.E7OriginalProductLineR38.Factors" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalProductLineR38.centralProduct
  unless declaration.toString == "Feit.E7OriginalProductLineR38.centralProduct" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalProductLineR38.torusGenerator
  unless declaration.toString == "Feit.E7OriginalProductLineR38.torusGenerator" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalProductLineR38.unipotentGenerator
  unless declaration.toString == "Feit.E7OriginalProductLineR38.unipotentGenerator" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := `Feit.E7OriginalTorusLiftR38.torusImageMap
  unless declaration.toString == "Feit.E7OriginalTorusLiftR38.torusImageMap" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.centralInl
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.centralInl" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.ambientProduct
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.productTorus
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productTorus" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.productUnipotent
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productUnipotent" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.fieldGenerator
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.fieldGenerator" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.standardUnit
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.standardUnit" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((((options).setBool `pp.deepTerms true).setBool `pp.proofs true).setBool `pp.fullNames true).setBool `pp.explicit false).setBool `pp.all false).setBool `pp.notation true).setBool `pp.universes false)) do
      let rendered := (← Meta.ppExpr info.type).pretty 120
      if rendered.contains '⋯' then
        throwError "Truncated endpoint type display: {declaration}"
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {rendered}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.pairMap
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap" do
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
  logInfo "FEIT_BODY_END _private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OriginalProductLineR38.Factors"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OriginalProductLineR38.Factors
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OriginalProductLineR38.Factors"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap" do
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
  logInfo "FEIT_BODY_END _private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OriginalProductLineR38.centralProduct"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OriginalProductLineR38.centralProduct
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OriginalProductLineR38.centralProduct"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OriginalProductLineR38.torusGenerator"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OriginalProductLineR38.torusGenerator
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OriginalProductLineR38.torusGenerator"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OriginalProductLineR38.unipotentGenerator"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OriginalProductLineR38.unipotentGenerator
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OriginalProductLineR38.unipotentGenerator"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.E7OriginalTorusLiftR38.torusImageMap"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.E7OriginalTorusLiftR38.torusImageMap
run_cmd do
  logInfo "FEIT_BODY_END Feit.E7OriginalTorusLiftR38.torusImageMap"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.centralInl"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.centralInl
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.centralInl" do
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
  logInfo "FEIT_BODY_END _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.centralInl"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.ambientProduct
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct" do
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
  logInfo "FEIT_BODY_END _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productTorus"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.productTorus
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productTorus" do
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
  logInfo "FEIT_BODY_END _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productTorus"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productUnipotent"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.productUnipotent
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productUnipotent" do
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
  logInfo "FEIT_BODY_END _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productUnipotent"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.fieldGenerator"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.fieldGenerator
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.fieldGenerator" do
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
  logInfo "FEIT_BODY_END _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.fieldGenerator"
run_cmd do
  logInfo "FEIT_BODY_BEGIN _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.standardUnit"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.standardUnit
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.standardUnit" do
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
  logInfo "FEIT_BODY_END _private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.standardUnit"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.pairMap_injective
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.pairMap_center
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap_center" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap_injective
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap_center
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap_center" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.E7OriginalProductLineR38.centralProduct_injective
feit_assert_only_standard_axioms Feit.E7OriginalProductLineR38.centralProduct_proper
feit_assert_only_standard_axioms Feit.E7OriginalProductLineR38.subgroup_generator
feit_assert_only_standard_axioms Feit.E7OriginalProductLineR38.original_product_line
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap_powers
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap_powers" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.E7OriginalProductLineR38.centralProduct_powers
feit_assert_only_standard_axioms Feit.E7OriginalTorusLiftR38.original_torus_lift
feit_assert_only_standard_axioms Feit.E7OriginalTorusLiftR38.torusImage_commutative
feit_assert_only_standard_axioms Feit.E7OriginalTorusLiftR38.torusImage_centralizes
feit_assert_only_standard_axioms Feit.E7OriginalTorusLiftR38.torusImage_stable
feit_assert_only_standard_axioms Feit.E7OriginalTorusLiftR38.torusImage_lang
feit_assert_only_standard_axioms Feit.E7OriginalTorusLiftR38.prime_matrix_fixed
feit_assert_only_standard_axioms Feit.OuterSemidirectCentralizerR38.centralizer_normal
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.automorphism_fixes_center
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.automorphism_fixes_center" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.ambientProduct_injective
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct_injective" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.ambientProduct_proper
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct_proper" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.complement
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.complement" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.fieldGenerator_order
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.fieldGenerator_order" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.standardUnit_primitive
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.standardUnit_primitive" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.outer_action_of_surjective_quotient
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.outer_action_of_surjective_quotient" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.torusOrder_coprime
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.torusOrder_coprime" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.matching_from_same_torus
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.matching_from_same_torus" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.torusOrder_neZero
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.torusOrder_neZero" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.SourceE7InnerFieldCarrierR38.original_inner_field
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.pairMap
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.pairMap" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.E7OriginalProductLineR38.Factors
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.E7OriginalProductLineR38 `Feit.E7OriginalProductLineR38.factorsMap
  unless declaration.toString == "_private.Feit.E7OriginalProductLineR38.0.Feit.E7OriginalProductLineR38.factorsMap" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.E7OriginalProductLineR38.centralProduct
feit_assert_only_standard_axioms Feit.E7OriginalProductLineR38.torusGenerator
feit_assert_only_standard_axioms Feit.E7OriginalProductLineR38.unipotentGenerator
feit_assert_only_standard_axioms Feit.E7OriginalTorusLiftR38.torusImageMap
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.centralInl
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.centralInl" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.ambientProduct
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.ambientProduct" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.productTorus
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productTorus" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.productUnipotent
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.productUnipotent" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.fieldGenerator
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.fieldGenerator" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.SourceE7InnerFieldCarrierR38 `Feit.SourceE7InnerFieldCarrierR38.standardUnit
  unless declaration.toString == "_private.Feit.SourceE7InnerFieldCarrierR38.0.Feit.SourceE7InnerFieldCarrierR38.standardUnit" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_module_axioms Feit.E7OriginalProductLineR38
feit_assert_module_axioms Feit.E7OriginalTorusLiftR38
feit_assert_module_axioms Feit.OuterSemidirectCentralizerR38
feit_assert_module_axioms Feit.SourceE7InnerFieldCarrierR38
