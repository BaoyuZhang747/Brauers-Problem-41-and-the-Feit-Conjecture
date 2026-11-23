import Feit.AxiomGate
import Feit.TwistedTotalPairR31

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TwistedTotalPairR31 `Feit.TwistedTotalPairR31.occurrence_finite
  unless declaration.toString == "_private.Feit.TwistedTotalPairR31.0.Feit.TwistedTotalPairR31.occurrence_finite" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TwistedTotalPairR31 `Feit.TwistedTotalPairR31.component_sum
  unless declaration.toString == "_private.Feit.TwistedTotalPairR31.0.Feit.TwistedTotalPairR31.component_sum" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TwistedTotalPairR31 `Feit.TwistedTotalPairR31.normal_character
  unless declaration.toString == "_private.Feit.TwistedTotalPairR31.0.Feit.TwistedTotalPairR31.normal_character" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.TwistedTotalPairR31.total_pair
  unless declaration.toString == "Feit.TwistedTotalPairR31.total_pair" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.TwistedTotalPairR31] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.TwistedTotalPairR31 `Feit.TwistedTotalPairR31.occurrence_finite
  unless declaration.toString == "_private.Feit.TwistedTotalPairR31.0.Feit.TwistedTotalPairR31.occurrence_finite" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TwistedTotalPairR31 `Feit.TwistedTotalPairR31.component_sum
  unless declaration.toString == "_private.Feit.TwistedTotalPairR31.0.Feit.TwistedTotalPairR31.component_sum" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TwistedTotalPairR31 `Feit.TwistedTotalPairR31.normal_character
  unless declaration.toString == "_private.Feit.TwistedTotalPairR31.0.Feit.TwistedTotalPairR31.normal_character" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.TwistedTotalPairR31.total_pair
run_cmd do
  let declaration := `Feit.TwistedTotalPairR31.total_pair
  unless declaration.toString == "Feit.TwistedTotalPairR31.total_pair" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TwistedTotalPairR31 `Feit.TwistedTotalPairR31.occurrence_finite
  unless declaration.toString == "_private.Feit.TwistedTotalPairR31.0.Feit.TwistedTotalPairR31.occurrence_finite" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TwistedTotalPairR31 `Feit.TwistedTotalPairR31.component_sum
  unless declaration.toString == "_private.Feit.TwistedTotalPairR31.0.Feit.TwistedTotalPairR31.component_sum" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.TwistedTotalPairR31 `Feit.TwistedTotalPairR31.normal_character
  unless declaration.toString == "_private.Feit.TwistedTotalPairR31.0.Feit.TwistedTotalPairR31.normal_character" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.TwistedTotalPairR31.total_pair
feit_assert_module_axioms Feit.TwistedTotalPairR31
