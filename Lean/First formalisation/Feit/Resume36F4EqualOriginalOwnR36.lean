import Feit.AxiomGate
import Feit.F4EqualVirtualProjectorR35
import Feit.F4EqualCohomologyR35
import Feit.F4RawLangActionR35
import Feit.F4EqualOriginalThetaR35
import Feit.F4EqualCyclicPreimageR35
import Feit.F4EqualTorusStabilizerR35
import Feit.F4EqualOriginalTraceR35
import Feit.F4EqualOriginalConclusionR35
import Feit.F4ProductCycleR35
import Feit.F4ProductCyclePointsR35
import Feit.F4ProductCycleActionsR35
import Feit.F4ProductRadicalActionR35
import Feit.F4ProductFixedPointsR35
import Feit.F4EqualTorusTraceCoordinatesR35
import Feit.F4OriginalProductActionR35
import Feit.F4OriginalTorusTraceR35

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.F4EqualVirtualProjectorR35.projected_single
  unless declaration.toString == "Feit.F4EqualVirtualProjectorR35.projected_single" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualVirtualProjectorR35.character_formula
  unless declaration.toString == "Feit.F4EqualVirtualProjectorR35.character_formula" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualVirtualProjectorR35.values_mem_of_integer
  unless declaration.toString == "Feit.F4EqualVirtualProjectorR35.values_mem_of_integer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualVirtualProjectorR35.galois_fixed
  unless declaration.toString == "Feit.F4EqualVirtualProjectorR35.galois_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualVirtualProjectorR35.restriction_pairing
  unless declaration.toString == "Feit.F4EqualVirtualProjectorR35.restriction_pairing" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCohomologyR35.omega_values
  unless declaration.toString == "Feit.F4EqualCohomologyR35.omega_values" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCohomologyR35.omega_integer
  unless declaration.toString == "Feit.F4EqualCohomologyR35.omega_integer" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCohomologyR35.projected_galois_fixed
  unless declaration.toString == "Feit.F4EqualCohomologyR35.projected_galois_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.pullbackAction_fst
  unless declaration.toString == "Feit.F4RawLangActionR35.pullbackAction_fst" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.overFiniteLimits
  unless declaration.toString == "Feit.F4RawLangActionR35.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.lang_translation
  unless declaration.toString == "Feit.F4RawLangActionR35.lang_translation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.lang_automorphism
  unless declaration.toString == "Feit.F4RawLangActionR35.lang_automorphism" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.normalAction_fst
  unless declaration.toString == "Feit.F4RawLangActionR35.normalAction_fst" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.automorphismAction_fst
  unless declaration.toString == "Feit.F4RawLangActionR35.automorphismAction_fst" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.action_covariance
  unless declaration.toString == "Feit.F4RawLangActionR35.action_covariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.action_on_raw
  unless declaration.toString == "Feit.F4RawLangActionR35.action_on_raw" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalThetaR35.lang_torus_stable_and_contains
  unless declaration.toString == "Feit.F4EqualOriginalThetaR35.lang_torus_stable_and_contains" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualOriginalThetaR35 `Feit.F4EqualOriginalThetaR35.fixed_by_power
  unless declaration.toString == "_private.Feit.F4EqualOriginalThetaR35.0.Feit.F4EqualOriginalThetaR35.fixed_by_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalThetaR35.original_theta_data
  unless declaration.toString == "Feit.F4EqualOriginalThetaR35.original_theta_data" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.cyclicGenerator_spans
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.cyclicGenerator_spans" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.cyclicEquiv_generator
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.cyclicEquiv_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.cyclicAction_generator
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.cyclicAction_generator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.cyclicAction_eq
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.cyclicAction_eq" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.preimageEquiv_left
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.preimageEquiv_left" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.preimageEquiv_right
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.preimageEquiv_right" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.finiteCarrier
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.finiteCarrier" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.projection_embed
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.projection_embed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.normalTorus
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.normalTorus" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusEquiv_val
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusEquiv_val" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torus_conjugation
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torus_conjugation" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusCharacter_apply
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusCharacter_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusCharacter_invariant
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusCharacter_invariant" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.inclusion_stabilizerMap
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.inclusion_stabilizerMap" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusCharacter_degree
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusCharacter_degree" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusCharacter_field
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusCharacter_field" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.cyclic_invariance
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.cyclic_invariance" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalTraceR35.restriction_pairing_from_raw_comparisons
  unless declaration.toString == "Feit.F4EqualOriginalTraceR35.restriction_pairing_from_raw_comparisons" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalConclusionR35.exists_original_equal_conclusions
  unless declaration.toString == "Feit.F4EqualOriginalConclusionR35.exists_original_equal_conclusions" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.descending_projection
  unless declaration.toString == "Feit.F4ProductCycleR35.descending_projection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.cycle_period
  unless declaration.toString == "Feit.F4ProductCycleR35.cycle_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.backward_period
  unless declaration.toString == "Feit.F4ProductCycleR35.backward_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.diagonal_power
  unless declaration.toString == "Feit.F4ProductCycleR35.diagonal_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.frobenius_period
  unless declaration.toString == "Feit.F4ProductCycleR35.frobenius_period" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.rotationAction_nat
  unless declaration.toString == "Feit.F4ProductCycleR35.rotationAction_nat" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.backward_commutes
  unless declaration.toString == "Feit.F4ProductCycleR35.backward_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.fixed_first
  unless declaration.toString == "Feit.F4ProductCycleR35.fixed_first" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.descending_fixed
  unless declaration.toString == "Feit.F4ProductCycleR35.descending_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.descending_backward
  unless declaration.toString == "Feit.F4ProductCycleR35.descending_backward" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.descending_projection_assoc
  unless declaration.toString == "Feit.F4ProductCycleR35.descending_projection_assoc" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.overFiniteLimits
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.groupFiniteLimits
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.embedding_power
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.embedding_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.tuple_projection
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.tuple_projection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.tuple_first
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.tuple_first" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.tuple_fixed
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.tuple_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.tuple_backward
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.tuple_backward" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.tuple_backward_power
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.tuple_backward_power" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.tuple_cyclic
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.tuple_cyclic" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleActionsR35.inclusion_backward
  unless declaration.toString == "Feit.F4ProductCycleActionsR35.inclusion_backward" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleActionsR35.inclusion_cyclic
  unless declaration.toString == "Feit.F4ProductCycleActionsR35.inclusion_cyclic" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleActionsR35.cyclic_commutes
  unless declaration.toString == "Feit.F4ProductCycleActionsR35.cyclic_commutes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductRadicalActionR35.overFiniteLimits
  unless declaration.toString == "Feit.F4ProductRadicalActionR35.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductRadicalActionR35.groupFiniteLimits
  unless declaration.toString == "Feit.F4ProductRadicalActionR35.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductRadicalActionR35.tuple_normalizes
  unless declaration.toString == "Feit.F4ProductRadicalActionR35.tuple_normalizes" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.overFiniteLimits
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.groupFiniteLimits
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.product_mono
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.product_mono" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.point_iteration
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.point_iteration" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.fixed_coordinates
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.fixed_coordinates" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.first_fixed
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.first_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.tuple_injective
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.tuple_injective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.fixed_surjective
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.fixed_surjective" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.fixedEquiv_first
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.fixedEquiv_first" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusTraceCoordinatesR35.normalized_sum_reindex
  unless declaration.toString == "Feit.F4EqualTorusTraceCoordinatesR35.normalized_sum_reindex" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalProductActionR35.overFiniteLimits
  unless declaration.toString == "Feit.F4OriginalProductActionR35.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalProductActionR35.groupFiniteLimits
  unless declaration.toString == "Feit.F4OriginalProductActionR35.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalProductActionR35.action_on_raw
  unless declaration.toString == "Feit.F4OriginalProductActionR35.action_on_raw" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalTorusTraceR35.overFiniteLimits
  unless declaration.toString == "Feit.F4OriginalTorusTraceR35.overFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalTorusTraceR35.groupFiniteLimits
  unless declaration.toString == "Feit.F4OriginalTorusTraceR35.groupFiniteLimits" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalTorusTraceR35.normalized_original_sum
  unless declaration.toString == "Feit.F4OriginalTorusTraceR35.normalized_original_sum" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalTorusTraceR35.oppositeFinite
  unless declaration.toString == "Feit.F4OriginalTorusTraceR35.oppositeFinite" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualVirtualProjectorR35.torusFintype
  unless declaration.toString == "Feit.F4EqualVirtualProjectorR35.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualVirtualProjectorR35.projected
  unless declaration.toString == "Feit.F4EqualVirtualProjectorR35.projected" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCohomologyR35.omega
  unless declaration.toString == "Feit.F4EqualCohomologyR35.omega" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.pullbackAction
  unless declaration.toString == "Feit.F4RawLangActionR35.pullbackAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.langMap
  unless declaration.toString == "Feit.F4RawLangActionR35.langMap" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.normalAction
  unless declaration.toString == "Feit.F4RawLangActionR35.normalAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.automorphismAction
  unless declaration.toString == "Feit.F4RawLangActionR35.automorphismAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.action
  unless declaration.toString == "Feit.F4RawLangActionR35.action" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.cyclicGenerator
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.cyclicGenerator" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.cyclicEquiv
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.cyclicEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.quotientAction
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.quotientAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.cyclicAction
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.cyclicAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.preimageEquiv
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.preimageEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.productAction
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.productAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.Carrier
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.Carrier" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.projection
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.projection" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.embed
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.embed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torus
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torus" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusEquiv
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusCharacter
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusCharacter" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.stabilizerMap
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.stabilizerMap" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalTraceR35.torusFintype
  unless declaration.toString == "Feit.F4EqualOriginalTraceR35.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalConclusionR35.torusFintype
  unless declaration.toString == "Feit.F4EqualOriginalConclusionR35.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.cycle
  unless declaration.toString == "Feit.F4ProductCycleR35.cycle" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.frobenius
  unless declaration.toString == "Feit.F4ProductCycleR35.frobenius" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.descending
  unless declaration.toString == "Feit.F4ProductCycleR35.descending" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.rotationAction
  unless declaration.toString == "Feit.F4ProductCycleR35.rotationAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.tuple
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.tuple" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductRadicalActionR35.radicalAction
  unless declaration.toString == "Feit.F4ProductRadicalActionR35.radicalAction" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.fixedTuple
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.fixedTuple" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.fixedEquiv
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.fixedEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4EqualTorusTraceCoordinatesR35.torusFintype
  unless declaration.toString == "Feit.F4EqualTorusTraceCoordinatesR35.torusFintype" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4OriginalProductActionR35.action
  unless declaration.toString == "Feit.F4OriginalProductActionR35.action" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.F4EqualVirtualProjectorR35, `Feit.F4EqualCohomologyR35, `Feit.F4RawLangActionR35, `Feit.F4EqualOriginalThetaR35, `Feit.F4EqualCyclicPreimageR35, `Feit.F4EqualTorusStabilizerR35, `Feit.F4EqualOriginalTraceR35, `Feit.F4EqualOriginalConclusionR35, `Feit.F4ProductCycleR35, `Feit.F4ProductCyclePointsR35, `Feit.F4ProductCycleActionsR35, `Feit.F4ProductRadicalActionR35, `Feit.F4ProductFixedPointsR35, `Feit.F4EqualTorusTraceCoordinatesR35, `Feit.F4OriginalProductActionR35, `Feit.F4OriginalTorusTraceR35] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualVirtualProjectorR35.projected_single
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualVirtualProjectorR35.character_formula
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualVirtualProjectorR35.values_mem_of_integer
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualVirtualProjectorR35.galois_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualVirtualProjectorR35.restriction_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualCohomologyR35.omega_values
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualCohomologyR35.omega_integer
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualCohomologyR35.projected_galois_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.F4RawLangActionR35.pullbackAction_fst
feit_assert_no_direct_conclusion_hypothesis Feit.F4RawLangActionR35.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4RawLangActionR35.lang_translation
feit_assert_no_direct_conclusion_hypothesis Feit.F4RawLangActionR35.lang_automorphism
feit_assert_no_direct_conclusion_hypothesis Feit.F4RawLangActionR35.normalAction_fst
feit_assert_no_direct_conclusion_hypothesis Feit.F4RawLangActionR35.automorphismAction_fst
feit_assert_no_direct_conclusion_hypothesis Feit.F4RawLangActionR35.action_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.F4RawLangActionR35.action_on_raw
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalThetaR35.lang_torus_stable_and_contains
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualOriginalThetaR35 `Feit.F4EqualOriginalThetaR35.fixed_by_power
  unless declaration.toString == "_private.Feit.F4EqualOriginalThetaR35.0.Feit.F4EqualOriginalThetaR35.fixed_by_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalThetaR35.original_theta_data
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualCyclicPreimageR35.cyclicGenerator_spans
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualCyclicPreimageR35.cyclicEquiv_generator
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualCyclicPreimageR35.cyclicAction_generator
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualCyclicPreimageR35.cyclicAction_eq
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualCyclicPreimageR35.preimageEquiv_left
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualCyclicPreimageR35.preimageEquiv_right
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.finiteCarrier
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.projection_embed
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.normalTorus
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.torusEquiv_val
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.torus_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.torusCharacter_apply
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.torusCharacter_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.inclusion_stabilizerMap
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.torusCharacter_degree
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.torusCharacter_field
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusStabilizerR35.cyclic_invariance
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalTraceR35.restriction_pairing_from_raw_comparisons
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualOriginalConclusionR35.exists_original_equal_conclusions
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.descending_projection
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.cycle_period
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.backward_period
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.diagonal_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.frobenius_period
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.rotationAction_nat
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.backward_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.fixed_first
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.descending_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.descending_backward
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleR35.descending_projection_assoc
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCyclePointsR35.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCyclePointsR35.groupFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCyclePointsR35.embedding_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCyclePointsR35.tuple_projection
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCyclePointsR35.tuple_first
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCyclePointsR35.tuple_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCyclePointsR35.tuple_backward
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCyclePointsR35.tuple_backward_power
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCyclePointsR35.tuple_cyclic
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleActionsR35.inclusion_backward
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleActionsR35.inclusion_cyclic
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductCycleActionsR35.cyclic_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductRadicalActionR35.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductRadicalActionR35.groupFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductRadicalActionR35.tuple_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductFixedPointsR35.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductFixedPointsR35.groupFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductFixedPointsR35.product_mono
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductFixedPointsR35.point_iteration
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductFixedPointsR35.fixed_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductFixedPointsR35.first_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductFixedPointsR35.tuple_injective
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductFixedPointsR35.fixed_surjective
feit_assert_no_direct_conclusion_hypothesis Feit.F4ProductFixedPointsR35.fixedEquiv_first
feit_assert_no_direct_conclusion_hypothesis Feit.F4EqualTorusTraceCoordinatesR35.normalized_sum_reindex
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalProductActionR35.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalProductActionR35.groupFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalProductActionR35.action_on_raw
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalTorusTraceR35.overFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalTorusTraceR35.groupFiniteLimits
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalTorusTraceR35.normalized_original_sum
feit_assert_no_direct_conclusion_hypothesis Feit.F4OriginalTorusTraceR35.oppositeFinite
run_cmd do
  let declaration := `Feit.F4EqualVirtualProjectorR35.projected
  unless declaration.toString == "Feit.F4EqualVirtualProjectorR35.projected" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualVirtualProjectorR35.character_formula
  unless declaration.toString == "Feit.F4EqualVirtualProjectorR35.character_formula" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualVirtualProjectorR35.restriction_pairing
  unless declaration.toString == "Feit.F4EqualVirtualProjectorR35.restriction_pairing" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualCohomologyR35.omega
  unless declaration.toString == "Feit.F4EqualCohomologyR35.omega" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualCohomologyR35.omega_values
  unless declaration.toString == "Feit.F4EqualCohomologyR35.omega_values" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualCohomologyR35.projected_galois_fixed
  unless declaration.toString == "Feit.F4EqualCohomologyR35.projected_galois_fixed" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.overFiniteLimits
  unless declaration.toString == "Feit.F4RawLangActionR35.overFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.action
  unless declaration.toString == "Feit.F4RawLangActionR35.action" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4RawLangActionR35.action_on_raw
  unless declaration.toString == "Feit.F4RawLangActionR35.action_on_raw" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalThetaR35.lang_torus_stable_and_contains
  unless declaration.toString == "Feit.F4EqualOriginalThetaR35.lang_torus_stable_and_contains" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalThetaR35.original_theta_data
  unless declaration.toString == "Feit.F4EqualOriginalThetaR35.original_theta_data" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.preimageEquiv
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.preimageEquiv" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.cyclicAction_eq
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.cyclicAction_eq" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualCyclicPreimageR35.preimageEquiv_left
  unless declaration.toString == "Feit.F4EqualCyclicPreimageR35.preimageEquiv_left" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.finiteCarrier
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.finiteCarrier" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.normalTorus
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.normalTorus" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusEquiv
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusEquiv" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusCharacter
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusCharacter" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.stabilizerMap
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.stabilizerMap" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusCharacter_invariant
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusCharacter_invariant" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.inclusion_stabilizerMap
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.inclusion_stabilizerMap" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.cyclic_invariance
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.cyclic_invariance" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusCharacter_degree
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusCharacter_degree" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusStabilizerR35.torusCharacter_field
  unless declaration.toString == "Feit.F4EqualTorusStabilizerR35.torusCharacter_field" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalTraceR35.restriction_pairing_from_raw_comparisons
  unless declaration.toString == "Feit.F4EqualOriginalTraceR35.restriction_pairing_from_raw_comparisons" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualOriginalConclusionR35.exists_original_equal_conclusions
  unless declaration.toString == "Feit.F4EqualOriginalConclusionR35.exists_original_equal_conclusions" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.frobenius_period
  unless declaration.toString == "Feit.F4ProductCycleR35.frobenius_period" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.descending_backward
  unless declaration.toString == "Feit.F4ProductCycleR35.descending_backward" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductCycleR35.rotationAction
  unless declaration.toString == "Feit.F4ProductCycleR35.rotationAction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.overFiniteLimits
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.overFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.groupFiniteLimits
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.groupFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.tuple
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.tuple" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductCyclePointsR35.tuple_cyclic
  unless declaration.toString == "Feit.F4ProductCyclePointsR35.tuple_cyclic" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductCycleActionsR35.inclusion_cyclic
  unless declaration.toString == "Feit.F4ProductCycleActionsR35.inclusion_cyclic" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductCycleActionsR35.cyclic_commutes
  unless declaration.toString == "Feit.F4ProductCycleActionsR35.cyclic_commutes" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductRadicalActionR35.overFiniteLimits
  unless declaration.toString == "Feit.F4ProductRadicalActionR35.overFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductRadicalActionR35.groupFiniteLimits
  unless declaration.toString == "Feit.F4ProductRadicalActionR35.groupFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductRadicalActionR35.radicalAction
  unless declaration.toString == "Feit.F4ProductRadicalActionR35.radicalAction" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductRadicalActionR35.tuple_normalizes
  unless declaration.toString == "Feit.F4ProductRadicalActionR35.tuple_normalizes" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.overFiniteLimits
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.overFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.groupFiniteLimits
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.groupFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.fixedEquiv
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.fixedEquiv" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.product_mono
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.product_mono" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4ProductFixedPointsR35.fixedEquiv_first
  unless declaration.toString == "Feit.F4ProductFixedPointsR35.fixedEquiv_first" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4EqualTorusTraceCoordinatesR35.normalized_sum_reindex
  unless declaration.toString == "Feit.F4EqualTorusTraceCoordinatesR35.normalized_sum_reindex" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalProductActionR35.overFiniteLimits
  unless declaration.toString == "Feit.F4OriginalProductActionR35.overFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalProductActionR35.groupFiniteLimits
  unless declaration.toString == "Feit.F4OriginalProductActionR35.groupFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalProductActionR35.action
  unless declaration.toString == "Feit.F4OriginalProductActionR35.action" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalProductActionR35.action_on_raw
  unless declaration.toString == "Feit.F4OriginalProductActionR35.action_on_raw" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalTorusTraceR35.overFiniteLimits
  unless declaration.toString == "Feit.F4OriginalTorusTraceR35.overFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalTorusTraceR35.groupFiniteLimits
  unless declaration.toString == "Feit.F4OriginalTorusTraceR35.groupFiniteLimits" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalTorusTraceR35.normalized_original_sum
  unless declaration.toString == "Feit.F4OriginalTorusTraceR35.normalized_original_sum" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4OriginalTorusTraceR35.oppositeFinite
  unless declaration.toString == "Feit.F4OriginalTorusTraceR35.oppositeFinite" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualVirtualProjectorR35.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualVirtualProjectorR35.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualVirtualProjectorR35.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualVirtualProjectorR35.projected"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualVirtualProjectorR35.projected
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualVirtualProjectorR35.projected"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualCohomologyR35.omega"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualCohomologyR35.omega
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualCohomologyR35.omega"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4RawLangActionR35.pullbackAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4RawLangActionR35.pullbackAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4RawLangActionR35.pullbackAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4RawLangActionR35.langMap"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4RawLangActionR35.langMap
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4RawLangActionR35.langMap"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4RawLangActionR35.normalAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4RawLangActionR35.normalAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4RawLangActionR35.normalAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4RawLangActionR35.automorphismAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4RawLangActionR35.automorphismAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4RawLangActionR35.automorphismAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4RawLangActionR35.action"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4RawLangActionR35.action
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4RawLangActionR35.action"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualCyclicPreimageR35.cyclicGenerator"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualCyclicPreimageR35.cyclicGenerator
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualCyclicPreimageR35.cyclicGenerator"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualCyclicPreimageR35.cyclicEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualCyclicPreimageR35.cyclicEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualCyclicPreimageR35.cyclicEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualCyclicPreimageR35.quotientAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualCyclicPreimageR35.quotientAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualCyclicPreimageR35.quotientAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualCyclicPreimageR35.cyclicAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualCyclicPreimageR35.cyclicAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualCyclicPreimageR35.cyclicAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualCyclicPreimageR35.preimageEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualCyclicPreimageR35.preimageEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualCyclicPreimageR35.preimageEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualTorusStabilizerR35.productAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualTorusStabilizerR35.productAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualTorusStabilizerR35.productAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualTorusStabilizerR35.Carrier"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualTorusStabilizerR35.Carrier
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualTorusStabilizerR35.Carrier"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualTorusStabilizerR35.projection"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualTorusStabilizerR35.projection
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualTorusStabilizerR35.projection"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualTorusStabilizerR35.embed"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualTorusStabilizerR35.embed
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualTorusStabilizerR35.embed"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualTorusStabilizerR35.torus"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualTorusStabilizerR35.torus
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualTorusStabilizerR35.torus"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualTorusStabilizerR35.torusEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualTorusStabilizerR35.torusEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualTorusStabilizerR35.torusEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualTorusStabilizerR35.torusCharacter"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualTorusStabilizerR35.torusCharacter
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualTorusStabilizerR35.torusCharacter"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualTorusStabilizerR35.stabilizerMap"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualTorusStabilizerR35.stabilizerMap
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualTorusStabilizerR35.stabilizerMap"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualOriginalTraceR35.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualOriginalTraceR35.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualOriginalTraceR35.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualOriginalConclusionR35.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualOriginalConclusionR35.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualOriginalConclusionR35.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4ProductCycleR35.cycle"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4ProductCycleR35.cycle
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4ProductCycleR35.cycle"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4ProductCycleR35.frobenius"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4ProductCycleR35.frobenius
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4ProductCycleR35.frobenius"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4ProductCycleR35.descending"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4ProductCycleR35.descending
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4ProductCycleR35.descending"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4ProductCycleR35.rotationAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4ProductCycleR35.rotationAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4ProductCycleR35.rotationAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4ProductCyclePointsR35.tuple"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4ProductCyclePointsR35.tuple
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4ProductCyclePointsR35.tuple"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4ProductRadicalActionR35.radicalAction"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4ProductRadicalActionR35.radicalAction
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4ProductRadicalActionR35.radicalAction"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4ProductFixedPointsR35.fixedTuple"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4ProductFixedPointsR35.fixedTuple
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4ProductFixedPointsR35.fixedTuple"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4ProductFixedPointsR35.fixedEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4ProductFixedPointsR35.fixedEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4ProductFixedPointsR35.fixedEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4EqualTorusTraceCoordinatesR35.torusFintype"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4EqualTorusTraceCoordinatesR35.torusFintype
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4EqualTorusTraceCoordinatesR35.torusFintype"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.F4OriginalProductActionR35.action"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.F4OriginalProductActionR35.action
run_cmd do
  logInfo "FEIT_BODY_END Feit.F4OriginalProductActionR35.action"
feit_assert_only_standard_axioms Feit.F4EqualVirtualProjectorR35.projected_single
feit_assert_only_standard_axioms Feit.F4EqualVirtualProjectorR35.character_formula
feit_assert_only_standard_axioms Feit.F4EqualVirtualProjectorR35.values_mem_of_integer
feit_assert_only_standard_axioms Feit.F4EqualVirtualProjectorR35.galois_fixed
feit_assert_only_standard_axioms Feit.F4EqualVirtualProjectorR35.restriction_pairing
feit_assert_only_standard_axioms Feit.F4EqualCohomologyR35.omega_values
feit_assert_only_standard_axioms Feit.F4EqualCohomologyR35.omega_integer
feit_assert_only_standard_axioms Feit.F4EqualCohomologyR35.projected_galois_fixed
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.pullbackAction_fst
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.overFiniteLimits
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.lang_translation
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.lang_automorphism
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.normalAction_fst
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.automorphismAction_fst
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.action_covariance
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.action_on_raw
feit_assert_only_standard_axioms Feit.F4EqualOriginalThetaR35.lang_torus_stable_and_contains
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4EqualOriginalThetaR35 `Feit.F4EqualOriginalThetaR35.fixed_by_power
  unless declaration.toString == "_private.Feit.F4EqualOriginalThetaR35.0.Feit.F4EqualOriginalThetaR35.fixed_by_power" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4EqualOriginalThetaR35.original_theta_data
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.cyclicGenerator_spans
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.cyclicEquiv_generator
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.cyclicAction_generator
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.cyclicAction_eq
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.preimageEquiv_left
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.preimageEquiv_right
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.finiteCarrier
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.projection_embed
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.normalTorus
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.torusEquiv_val
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.torus_conjugation
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.torusCharacter_apply
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.torusCharacter_invariant
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.inclusion_stabilizerMap
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.torusCharacter_degree
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.torusCharacter_field
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.cyclic_invariance
feit_assert_only_standard_axioms Feit.F4EqualOriginalTraceR35.restriction_pairing_from_raw_comparisons
feit_assert_only_standard_axioms Feit.F4EqualOriginalConclusionR35.exists_original_equal_conclusions
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.descending_projection
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.cycle_period
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.backward_period
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.diagonal_power
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.frobenius_period
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.rotationAction_nat
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.backward_commutes
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.fixed_first
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.descending_fixed
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.descending_backward
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.descending_projection_assoc
feit_assert_only_standard_axioms Feit.F4ProductCyclePointsR35.overFiniteLimits
feit_assert_only_standard_axioms Feit.F4ProductCyclePointsR35.groupFiniteLimits
feit_assert_only_standard_axioms Feit.F4ProductCyclePointsR35.embedding_power
feit_assert_only_standard_axioms Feit.F4ProductCyclePointsR35.tuple_projection
feit_assert_only_standard_axioms Feit.F4ProductCyclePointsR35.tuple_first
feit_assert_only_standard_axioms Feit.F4ProductCyclePointsR35.tuple_fixed
feit_assert_only_standard_axioms Feit.F4ProductCyclePointsR35.tuple_backward
feit_assert_only_standard_axioms Feit.F4ProductCyclePointsR35.tuple_backward_power
feit_assert_only_standard_axioms Feit.F4ProductCyclePointsR35.tuple_cyclic
feit_assert_only_standard_axioms Feit.F4ProductCycleActionsR35.inclusion_backward
feit_assert_only_standard_axioms Feit.F4ProductCycleActionsR35.inclusion_cyclic
feit_assert_only_standard_axioms Feit.F4ProductCycleActionsR35.cyclic_commutes
feit_assert_only_standard_axioms Feit.F4ProductRadicalActionR35.overFiniteLimits
feit_assert_only_standard_axioms Feit.F4ProductRadicalActionR35.groupFiniteLimits
feit_assert_only_standard_axioms Feit.F4ProductRadicalActionR35.tuple_normalizes
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.overFiniteLimits
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.groupFiniteLimits
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.product_mono
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.point_iteration
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.fixed_coordinates
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.first_fixed
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.tuple_injective
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.fixed_surjective
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.fixedEquiv_first
feit_assert_only_standard_axioms Feit.F4EqualTorusTraceCoordinatesR35.normalized_sum_reindex
feit_assert_only_standard_axioms Feit.F4OriginalProductActionR35.overFiniteLimits
feit_assert_only_standard_axioms Feit.F4OriginalProductActionR35.groupFiniteLimits
feit_assert_only_standard_axioms Feit.F4OriginalProductActionR35.action_on_raw
feit_assert_only_standard_axioms Feit.F4OriginalTorusTraceR35.overFiniteLimits
feit_assert_only_standard_axioms Feit.F4OriginalTorusTraceR35.groupFiniteLimits
feit_assert_only_standard_axioms Feit.F4OriginalTorusTraceR35.normalized_original_sum
feit_assert_only_standard_axioms Feit.F4OriginalTorusTraceR35.oppositeFinite
feit_assert_only_standard_axioms Feit.F4EqualVirtualProjectorR35.torusFintype
feit_assert_only_standard_axioms Feit.F4EqualVirtualProjectorR35.projected
feit_assert_only_standard_axioms Feit.F4EqualCohomologyR35.omega
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.pullbackAction
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.langMap
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.normalAction
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.automorphismAction
feit_assert_only_standard_axioms Feit.F4RawLangActionR35.action
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.cyclicGenerator
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.cyclicEquiv
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.quotientAction
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.cyclicAction
feit_assert_only_standard_axioms Feit.F4EqualCyclicPreimageR35.preimageEquiv
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.productAction
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.Carrier
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.projection
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.embed
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.torus
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.torusEquiv
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.torusCharacter
feit_assert_only_standard_axioms Feit.F4EqualTorusStabilizerR35.stabilizerMap
feit_assert_only_standard_axioms Feit.F4EqualOriginalTraceR35.torusFintype
feit_assert_only_standard_axioms Feit.F4EqualOriginalConclusionR35.torusFintype
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.cycle
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.frobenius
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.descending
feit_assert_only_standard_axioms Feit.F4ProductCycleR35.rotationAction
feit_assert_only_standard_axioms Feit.F4ProductCyclePointsR35.tuple
feit_assert_only_standard_axioms Feit.F4ProductRadicalActionR35.radicalAction
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.fixedTuple
feit_assert_only_standard_axioms Feit.F4ProductFixedPointsR35.fixedEquiv
feit_assert_only_standard_axioms Feit.F4EqualTorusTraceCoordinatesR35.torusFintype
feit_assert_only_standard_axioms Feit.F4OriginalProductActionR35.action
feit_assert_module_axioms Feit.F4EqualVirtualProjectorR35
feit_assert_module_axioms Feit.F4EqualCohomologyR35
feit_assert_module_axioms Feit.F4RawLangActionR35
feit_assert_module_axioms Feit.F4EqualOriginalThetaR35
feit_assert_module_axioms Feit.F4EqualCyclicPreimageR35
feit_assert_module_axioms Feit.F4EqualTorusStabilizerR35
feit_assert_module_axioms Feit.F4EqualOriginalTraceR35
feit_assert_module_axioms Feit.F4EqualOriginalConclusionR35
feit_assert_module_axioms Feit.F4ProductCycleR35
feit_assert_module_axioms Feit.F4ProductCyclePointsR35
feit_assert_module_axioms Feit.F4ProductCycleActionsR35
feit_assert_module_axioms Feit.F4ProductRadicalActionR35
feit_assert_module_axioms Feit.F4ProductFixedPointsR35
feit_assert_module_axioms Feit.F4EqualTorusTraceCoordinatesR35
feit_assert_module_axioms Feit.F4OriginalProductActionR35
feit_assert_module_axioms Feit.F4OriginalTorusTraceR35
