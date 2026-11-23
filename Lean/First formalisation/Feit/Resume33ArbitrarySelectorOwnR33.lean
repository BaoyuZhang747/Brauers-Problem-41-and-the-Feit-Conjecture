import Feit.AxiomGate
import Feit.ArbitrarySelectorCoverR33
import Feit.ArbitrarySelectorMatchedR33

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normalRepresentation_irreducible
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normalRepresentation_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normalRepresentation_invariant
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normalRepresentation_invariant" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.embedding_injective
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.embedding_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normal_eq_range
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normal_eq_range" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.action_embedding
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.action_embedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.action_range
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.action_range" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.conjugation_embedding
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.conjugation_embedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lower_eq_preimage
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lower_eq_preimage" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normal_sup_lower
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normal_sup_lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.embedding_mem_lower
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.embedding_mem_lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normal_inf_lower
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normal_inf_lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.centralizer_le_lower
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.centralizer_le_lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.representation_normal
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.representation_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.representation_comp_normal
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.representation_comp_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normal_restriction_irreducible
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normal_restriction_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.representation_irreducible
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.representation_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.representation_embedding
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.representation_embedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.representation_intertwines
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.representation_intertwines" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerAction_val
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerAction_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction_val
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction_eta
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction_eta" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.intersection_proper
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.intersection_proper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.representation_centralizer
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.representation_centralizer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerRepresentation_apply_val
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerRepresentation_apply_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.stabilizerEmbedding_val
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.stabilizerEmbedding_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerRepresentation_comp_stabilizer
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerRepresentation_comp_stabilizer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerRepresentation_irreducible
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerRepresentation_irreducible" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerRepresentation_comp_original
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerRepresentation_comp_original" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerRepresentation_centralizer
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerRepresentation_centralizer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerRepresentation_original_character
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerRepresentation_original_character" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normalEquiv_val
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normalEquiv_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.intersectionEquiv_val
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.intersectionEquiv_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normalCharacter_apply
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normalCharacter_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normalCharacter_field
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normalCharacter_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.intersectionCharacter_apply
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.intersectionCharacter_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.intersectionCharacter_field
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.intersectionCharacter_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.upper_affords_normal
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.upper_affords_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lower_affords_intersection
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lower_affords_intersection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.geometry
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.transported_action_image
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.transported_action_image" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.source_field_inclusion
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.source_field_inclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normal_restriction_field
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normal_restriction_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.matchedPair_alpha
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.matchedPair_alpha" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.exists_isotypic_witness
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.exists_isotypic_witness" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.Base
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.Base" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.baseNormal
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.baseNormal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.baseNormalEquiv
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.baseNormalEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normalRepresentation
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normalRepresentation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.cocycle
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.cocycle" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.Cover
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.Cover" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.embedding
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.embedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normal
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.action
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.action" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lower
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lower" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.complexInclusion
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.complexInclusion" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.projective
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.projective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.representation
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.representation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerAction
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.centralizerCharacter
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.centralizerCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.lowerRepresentation
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.lowerRepresentation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.stabilizerEmbedding
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.stabilizerEmbedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.originalLowerEmbedding
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.originalLowerEmbedding" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normalEquiv
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normalEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.intersectionEquiv
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.intersectionEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.normalCharacter
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.normalCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.intersectionCharacter
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.intersectionCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.matchedPair
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.matchedPair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.IsotypicWitness
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.IsotypicWitness" do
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
  let environment ← getEnv
  for moduleName in #[`Feit.ArbitrarySelectorCoverR33, `Feit.ArbitrarySelectorMatchedR33] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.normalRepresentation_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.normalRepresentation_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.embedding_injective
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.normal_eq_range
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.action_embedding
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.action_range
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.conjugation_embedding
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lower_eq_preimage
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.normal_sup_lower
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.embedding_mem_lower
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.normal_inf_lower
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.centralizer_le_lower
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.representation_normal
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.representation_comp_normal
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.normal_restriction_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.representation_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.representation_embedding
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.representation_intertwines
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lowerAction_val
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction_val
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction_eta
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.intersection_proper
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.representation_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lowerRepresentation_apply_val
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.stabilizerEmbedding_val
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lowerRepresentation_comp_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lowerRepresentation_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lowerRepresentation_comp_original
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lowerRepresentation_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lowerRepresentation_original_character
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.normalEquiv_val
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.intersectionEquiv_val
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.normalCharacter_apply
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.normalCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.intersectionCharacter_apply
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.intersectionCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.upper_affords_normal
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.lower_affords_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.geometry
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.transported_action_image
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.source_field_inclusion
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.normal_restriction_field
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.matchedPair_alpha
feit_assert_no_direct_conclusion_hypothesis Feit.ArbitrarySelectorCoverR33.exists_isotypic_witness
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.matchedPair
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.matchedPair" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.exists_isotypic_witness
  unless declaration.toString == "Feit.ArbitrarySelectorCoverR33.exists_isotypic_witness" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ArbitrarySelectorCoverR33.IsotypicWitness.mk
  let info ← getConstInfo declaration
  match info with
  | .ctorInfo _ => pure ()
  | _ => throwError "Expected exact input constructor"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry do
    throwError "Input constructor type contains sorry"
  liftTermElabM do
    withOptions (fun options => ((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false)) do
      logInfo m!"FEIT_CONSTRUCTOR_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normalRepresentation_irreducible
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normalRepresentation_invariant
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.embedding_injective
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normal_eq_range
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.action_embedding
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.action_range
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.conjugation_embedding
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lower_eq_preimage
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normal_sup_lower
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.embedding_mem_lower
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normal_inf_lower
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.centralizer_le_lower
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.representation_normal
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.representation_comp_normal
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normal_restriction_irreducible
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.representation_irreducible
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.representation_embedding
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.representation_intertwines
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerAction_val
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction_val
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction_eta
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.intersection_proper
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.representation_centralizer
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerRepresentation_apply_val
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.stabilizerEmbedding_val
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerRepresentation_comp_stabilizer
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerRepresentation_irreducible
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerRepresentation_comp_original
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerRepresentation_centralizer
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerRepresentation_original_character
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normalEquiv_val
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.intersectionEquiv_val
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normalCharacter_apply
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normalCharacter_field
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.intersectionCharacter_apply
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.intersectionCharacter_field
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.upper_affords_normal
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lower_affords_intersection
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.geometry
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.transported_action_image
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.source_field_inclusion
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normal_restriction_field
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.matchedPair_alpha
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.exists_isotypic_witness
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.Base
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.baseNormal
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.baseNormalEquiv
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normalRepresentation
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.cocycle
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.Cover
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.embedding
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normal
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.action
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lower
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.complexInclusion
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.projective
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.representation
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerAction
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerSubgroupAction
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.centralizerCharacter
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.lowerRepresentation
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.stabilizerEmbedding
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.originalLowerEmbedding
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normalEquiv
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.intersectionEquiv
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.normalCharacter
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.intersectionCharacter
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.matchedPair
feit_assert_only_standard_axioms Feit.ArbitrarySelectorCoverR33.IsotypicWitness
feit_assert_module_axioms Feit.ArbitrarySelectorCoverR33
feit_assert_module_axioms Feit.ArbitrarySelectorMatchedR33
