import Feit.AxiomGate
import Feit.F4IsolatedInvolutionFixedPairR34

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4IsolatedInvolutionFixedPairR34 `Feit.F4IsolatedInvolutionFixedPairR34.small_relative_rational_conditions
  unless declaration.toString == "_private.Feit.F4IsolatedInvolutionFixedPairR34.0.Feit.F4IsolatedInvolutionFixedPairR34.small_relative_rational_conditions" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4IsolatedInvolutionFixedPairR34 `Feit.F4IsolatedInvolutionFixedPairR34.faithful_geometry
  unless declaration.toString == "_private.Feit.F4IsolatedInvolutionFixedPairR34.0.Feit.F4IsolatedInvolutionFixedPairR34.faithful_geometry" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4IsolatedInvolutionFixedPairR34.exists_original_involution_fixed_pair
  unless declaration.toString == "Feit.F4IsolatedInvolutionFixedPairR34.exists_original_involution_fixed_pair" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.F4IsolatedInvolutionFixedPairR34] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.F4IsolatedInvolutionFixedPairR34 `Feit.F4IsolatedInvolutionFixedPairR34.small_relative_rational_conditions
  unless declaration.toString == "_private.Feit.F4IsolatedInvolutionFixedPairR34.0.Feit.F4IsolatedInvolutionFixedPairR34.small_relative_rational_conditions" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4IsolatedInvolutionFixedPairR34 `Feit.F4IsolatedInvolutionFixedPairR34.faithful_geometry
  unless declaration.toString == "_private.Feit.F4IsolatedInvolutionFixedPairR34.0.Feit.F4IsolatedInvolutionFixedPairR34.faithful_geometry" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4IsolatedInvolutionFixedPairR34.exists_original_involution_fixed_pair
run_cmd do
  let declaration := `Feit.F4IsolatedInvolutionFixedPairR34.exists_original_involution_fixed_pair
  unless declaration.toString == "Feit.F4IsolatedInvolutionFixedPairR34.exists_original_involution_fixed_pair" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4IsolatedInvolutionFixedPairR34 `Feit.F4IsolatedInvolutionFixedPairR34.small_relative_rational_conditions
  unless declaration.toString == "_private.Feit.F4IsolatedInvolutionFixedPairR34.0.Feit.F4IsolatedInvolutionFixedPairR34.small_relative_rational_conditions" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4IsolatedInvolutionFixedPairR34 `Feit.F4IsolatedInvolutionFixedPairR34.faithful_geometry
  unless declaration.toString == "_private.Feit.F4IsolatedInvolutionFixedPairR34.0.Feit.F4IsolatedInvolutionFixedPairR34.faithful_geometry" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4IsolatedInvolutionFixedPairR34.exists_original_involution_fixed_pair
feit_assert_module_axioms Feit.F4IsolatedInvolutionFixedPairR34
