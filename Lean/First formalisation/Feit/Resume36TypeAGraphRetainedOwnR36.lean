import Feit.AxiomGate
import Feit.SourceMixedVaryingCompactSupportR9
import Feit.SourceMixedExplicitNormalActionR10

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Linear.eulerTrace_reduction
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Linear.eulerTrace_reduction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Linear.contract_reduction
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Linear.contract_reduction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.eulerTrace_reduction
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.eulerTrace_reduction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.contract_reduction
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.contract_reduction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Linear.overFiniteLimits
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Linear.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Linear.groupFiniteLimits
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Linear.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.finiteSpecial
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.finiteSpecial" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.overFiniteLimits
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.groupFiniteLimits
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Linear.fullAction_diagonal
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Linear.fullAction_diagonal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Linear.fullAction_original_normal
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Linear.fullAction_original_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Linear.eulerTrace_original_normal
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Linear.eulerTrace_original_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Linear.original_finite_common_cover
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Linear.original_finite_common_cover" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.fullAction_diagonal
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Unitary.fullAction_diagonal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.fullAction_original_normal
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Unitary.fullAction_original_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.eulerTrace_original_normal
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Unitary.eulerTrace_original_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.original_finite_common_cover
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Unitary.original_finite_common_cover" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Linear.overFiniteLimits
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Linear.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Linear.groupFiniteLimits
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Linear.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Linear.specialNormal
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Linear.specialNormal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.overFiniteLimits
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Unitary.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.groupFiniteLimits
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Unitary.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.finiteSpecial
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Unitary.finiteSpecial" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.specialNormal
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Unitary.specialNormal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Linear.torusFintype
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Linear.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Linear.varyingGeometry
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Linear.varyingGeometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Linear.originalGeometry
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Linear.originalGeometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.varyingGeometry
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.varyingGeometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.originalGeometry
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.originalGeometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Linear.torusFintype
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Linear.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.torusFintype
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Unitary.torusFintype" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.SourceMixedVaryingCompactSupportR9, `Feit.SourceMixedExplicitNormalActionR10] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingCompactSupportR9.Linear.eulerTrace_reduction
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingCompactSupportR9.Linear.contract_reduction
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingCompactSupportR9.Unitary.eulerTrace_reduction
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingCompactSupportR9.Unitary.contract_reduction
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingCompactSupportR9.Linear.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingCompactSupportR9.Linear.groupFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingCompactSupportR9.Unitary.finiteSpecial
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingCompactSupportR9.Unitary.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedVaryingCompactSupportR9.Unitary.groupFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Linear.fullAction_diagonal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Linear.fullAction_original_normal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Linear.eulerTrace_original_normal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Linear.original_finite_common_cover
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Unitary.fullAction_diagonal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Unitary.fullAction_original_normal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Unitary.eulerTrace_original_normal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Unitary.original_finite_common_cover
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Linear.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Linear.groupFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Linear.specialNormal
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Unitary.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Unitary.groupFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Unitary.finiteSpecial
feit_assert_no_direct_conclusion_hypothesis Feit.SourceMixedExplicitNormalActionR10.Unitary.specialNormal
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Linear.contract_reduction
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Linear.contract_reduction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Linear.varyingGeometry
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Linear.varyingGeometry" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Linear.originalGeometry
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Linear.originalGeometry" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.contract_reduction
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.contract_reduction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.varyingGeometry
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.varyingGeometry" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceMixedVaryingCompactSupportR9.Unitary.originalGeometry
  unless declaration.toString == "Feit.SourceMixedVaryingCompactSupportR9.Unitary.originalGeometry" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Linear.original_finite_common_cover
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Linear.original_finite_common_cover" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.SourceMixedExplicitNormalActionR10.Unitary.original_finite_common_cover
  unless declaration.toString == "Feit.SourceMixedExplicitNormalActionR10.Unitary.original_finite_common_cover" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceMixedVaryingCompactSupportR9.Linear.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceMixedVaryingCompactSupportR9.Linear.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceMixedVaryingCompactSupportR9.Linear.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceMixedVaryingCompactSupportR9.Linear.varyingGeometry"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceMixedVaryingCompactSupportR9.Linear.varyingGeometry
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceMixedVaryingCompactSupportR9.Linear.varyingGeometry"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceMixedVaryingCompactSupportR9.Linear.originalGeometry"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceMixedVaryingCompactSupportR9.Linear.originalGeometry
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceMixedVaryingCompactSupportR9.Linear.originalGeometry"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceMixedVaryingCompactSupportR9.Unitary.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceMixedVaryingCompactSupportR9.Unitary.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceMixedVaryingCompactSupportR9.Unitary.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceMixedVaryingCompactSupportR9.Unitary.varyingGeometry"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceMixedVaryingCompactSupportR9.Unitary.varyingGeometry
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceMixedVaryingCompactSupportR9.Unitary.varyingGeometry"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceMixedVaryingCompactSupportR9.Unitary.originalGeometry"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceMixedVaryingCompactSupportR9.Unitary.originalGeometry
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceMixedVaryingCompactSupportR9.Unitary.originalGeometry"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceMixedExplicitNormalActionR10.Linear.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceMixedExplicitNormalActionR10.Linear.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceMixedExplicitNormalActionR10.Linear.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.SourceMixedExplicitNormalActionR10.Unitary.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.SourceMixedExplicitNormalActionR10.Unitary.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.SourceMixedExplicitNormalActionR10.Unitary.torusFintype"
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Linear.eulerTrace_reduction
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Linear.contract_reduction
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Unitary.eulerTrace_reduction
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Unitary.contract_reduction
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Linear.overFiniteLimits
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Linear.groupFiniteLimits
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Unitary.finiteSpecial
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Unitary.overFiniteLimits
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Unitary.groupFiniteLimits
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Linear.fullAction_diagonal
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Linear.fullAction_original_normal
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Linear.eulerTrace_original_normal
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Linear.original_finite_common_cover
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Unitary.fullAction_diagonal
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Unitary.fullAction_original_normal
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Unitary.eulerTrace_original_normal
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Unitary.original_finite_common_cover
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Linear.overFiniteLimits
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Linear.groupFiniteLimits
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Linear.specialNormal
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Unitary.overFiniteLimits
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Unitary.groupFiniteLimits
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Unitary.finiteSpecial
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Unitary.specialNormal
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Linear.varyingGeometry
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Linear.originalGeometry
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Unitary.torusFintype
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Unitary.varyingGeometry
feit_assert_only_standard_axioms Feit.SourceMixedVaryingCompactSupportR9.Unitary.originalGeometry
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Linear.torusFintype
feit_assert_only_standard_axioms Feit.SourceMixedExplicitNormalActionR10.Unitary.torusFintype
feit_assert_module_axioms Feit.SourceMixedVaryingCompactSupportR9
feit_assert_module_axioms Feit.SourceMixedExplicitNormalActionR10
