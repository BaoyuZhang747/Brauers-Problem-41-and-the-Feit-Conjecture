import Feit.AxiomGate
import Feit.G2SplitOriginalGeometryR31
import Feit.G2SplitOriginalFixedPairR31
import Feit.G2SplitOriginalOppositePairR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.G2SplitOriginalGeometryR31.center_eq_bot
  unless declaration.toString == "Feit.G2SplitOriginalGeometryR31.center_eq_bot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot
  unless declaration.toString == "Feit.G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2SplitOriginalGeometryR31.borel_and_torus_proper
  unless declaration.toString == "Feit.G2SplitOriginalGeometryR31.borel_and_torus_proper" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2SplitOriginalGeometryR31.opposition_empty
  unless declaration.toString == "Feit.G2SplitOriginalGeometryR31.opposition_empty" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2SplitOriginalGeometryR31.canonical_lift_conditions
  unless declaration.toString == "Feit.G2SplitOriginalGeometryR31.canonical_lift_conditions" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2SplitOriginalFixedPairR31 `Feit.G2SplitOriginalFixedPairR31.cubic_source_fixed
  unless declaration.toString == "_private.Feit.G2SplitOriginalFixedPairR31.0.Feit.G2SplitOriginalFixedPairR31.cubic_source_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2SplitOriginalFixedPairR31.exists_original_fixed_pair
  unless declaration.toString == "Feit.G2SplitOriginalFixedPairR31.exists_original_fixed_pair" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2SplitOriginalOppositePairR31 `Feit.G2SplitOriginalOppositePairR31.cubic_source_fixed
  unless declaration.toString == "_private.Feit.G2SplitOriginalOppositePairR31.0.Feit.G2SplitOriginalOppositePairR31.cubic_source_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2SplitOriginalOppositePairR31 `Feit.G2SplitOriginalOppositePairR31.matched_of_extension
  unless declaration.toString == "_private.Feit.G2SplitOriginalOppositePairR31.0.Feit.G2SplitOriginalOppositePairR31.matched_of_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2SplitOriginalOppositePairR31.exists_original_opposite_pair
  unless declaration.toString == "Feit.G2SplitOriginalOppositePairR31.exists_original_opposite_pair" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.G2SplitOriginalGeometryR31, `Feit.G2SplitOriginalFixedPairR31, `Feit.G2SplitOriginalOppositePairR31] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitOriginalGeometryR31.center_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitOriginalGeometryR31.borel_and_torus_proper
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitOriginalGeometryR31.opposition_empty
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitOriginalGeometryR31.canonical_lift_conditions
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2SplitOriginalFixedPairR31 `Feit.G2SplitOriginalFixedPairR31.cubic_source_fixed
  unless declaration.toString == "_private.Feit.G2SplitOriginalFixedPairR31.0.Feit.G2SplitOriginalFixedPairR31.cubic_source_fixed" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitOriginalFixedPairR31.exists_original_fixed_pair
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2SplitOriginalOppositePairR31 `Feit.G2SplitOriginalOppositePairR31.cubic_source_fixed
  unless declaration.toString == "_private.Feit.G2SplitOriginalOppositePairR31.0.Feit.G2SplitOriginalOppositePairR31.cubic_source_fixed" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2SplitOriginalOppositePairR31 `Feit.G2SplitOriginalOppositePairR31.matched_of_extension
  unless declaration.toString == "_private.Feit.G2SplitOriginalOppositePairR31.0.Feit.G2SplitOriginalOppositePairR31.matched_of_extension" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.G2SplitOriginalOppositePairR31.exists_original_opposite_pair
run_cmd do
  let declaration := `Feit.G2SplitOriginalFixedPairR31.exists_original_fixed_pair
  unless declaration.toString == "Feit.G2SplitOriginalFixedPairR31.exists_original_fixed_pair" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true).setBool `pp.deepTerms true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2SplitOriginalOppositePairR31.exists_original_opposite_pair
  unless declaration.toString == "Feit.G2SplitOriginalOppositePairR31.exists_original_opposite_pair" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true).setBool `pp.deepTerms true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.G2SplitOriginalFixedPairR31.exists_original_fixed_pair
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Exists 2 do
        throwError "Expected outer existential on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      withOptions (fun options => ((((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true).setBool `pp.deepTerms true)) do
        logInfo m!"FEIT_EXISTENTIAL_DOMAIN {declaration}: {domain}"
run_cmd do
  let declaration := `Feit.G2SplitOriginalOppositePairR31.exists_original_opposite_pair
  liftTermElabM do
    let info ← getConstInfo declaration
    forallTelescope info.type fun _ conclusion => do
      unless conclusion.isAppOfArity ``Exists 2 do
        throwError "Expected outer existential on {declaration}"
      let domain := conclusion.getAppArgs[0]!
      withOptions (fun options => ((((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true).setBool `pp.deepTerms true)) do
        logInfo m!"FEIT_EXISTENTIAL_DOMAIN {declaration}: {domain}"
feit_assert_only_standard_axioms Feit.G2SplitOriginalGeometryR31.center_eq_bot
feit_assert_only_standard_axioms Feit.G2SplitOriginalGeometryR31.outer_inf_inner_eq_bot
feit_assert_only_standard_axioms Feit.G2SplitOriginalGeometryR31.borel_and_torus_proper
feit_assert_only_standard_axioms Feit.G2SplitOriginalGeometryR31.opposition_empty
feit_assert_only_standard_axioms Feit.G2SplitOriginalGeometryR31.canonical_lift_conditions
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2SplitOriginalFixedPairR31 `Feit.G2SplitOriginalFixedPairR31.cubic_source_fixed
  unless declaration.toString == "_private.Feit.G2SplitOriginalFixedPairR31.0.Feit.G2SplitOriginalFixedPairR31.cubic_source_fixed" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.G2SplitOriginalFixedPairR31.exists_original_fixed_pair
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2SplitOriginalOppositePairR31 `Feit.G2SplitOriginalOppositePairR31.cubic_source_fixed
  unless declaration.toString == "_private.Feit.G2SplitOriginalOppositePairR31.0.Feit.G2SplitOriginalOppositePairR31.cubic_source_fixed" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2SplitOriginalOppositePairR31 `Feit.G2SplitOriginalOppositePairR31.matched_of_extension
  unless declaration.toString == "_private.Feit.G2SplitOriginalOppositePairR31.0.Feit.G2SplitOriginalOppositePairR31.matched_of_extension" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.G2SplitOriginalOppositePairR31.exists_original_opposite_pair
feit_assert_module_axioms Feit.G2SplitOriginalGeometryR31
feit_assert_module_axioms Feit.G2SplitOriginalFixedPairR31
feit_assert_module_axioms Feit.G2SplitOriginalOppositePairR31
