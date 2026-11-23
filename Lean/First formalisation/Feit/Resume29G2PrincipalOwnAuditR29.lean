import Feit.AxiomGate
import Feit.G2OriginalPrincipalMatchedR28

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalPrincipalMatchedR28 `Feit.G2OriginalPrincipalMatchedR28.point_label_realization
  unless declaration.toString == "_private.Feit.G2OriginalPrincipalMatchedR28.0.Feit.G2OriginalPrincipalMatchedR28.point_label_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalMatchedR28.label_realization
  unless declaration.toString == "Feit.G2OriginalPrincipalMatchedR28.label_realization" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalMatchedR28.principal_realization
  unless declaration.toString == "Feit.G2OriginalPrincipalMatchedR28.principal_realization" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.G2OriginalPrincipalMatchedR28] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalPrincipalMatchedR28 `Feit.G2OriginalPrincipalMatchedR28.point_label_realization
  unless declaration.toString == "_private.Feit.G2OriginalPrincipalMatchedR28.0.Feit.G2OriginalPrincipalMatchedR28.point_label_realization" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalPrincipalMatchedR28 `Feit.G2OriginalPrincipalMatchedR28.point_label_realization
  unless declaration.toString == "_private.Feit.G2OriginalPrincipalMatchedR28.0.Feit.G2OriginalPrincipalMatchedR28.point_label_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalMatchedR28.label_realization
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalMatchedR28.label_realization
  unless declaration.toString == "Feit.G2OriginalPrincipalMatchedR28.label_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_no_direct_conclusion_hypothesis Feit.G2OriginalPrincipalMatchedR28.principal_realization
run_cmd do
  let declaration := `Feit.G2OriginalPrincipalMatchedR28.principal_realization
  unless declaration.toString == "Feit.G2OriginalPrincipalMatchedR28.principal_realization" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => (((((options.setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.G2OriginalPrincipalMatchedR28 `Feit.G2OriginalPrincipalMatchedR28.point_label_realization
  unless declaration.toString == "_private.Feit.G2OriginalPrincipalMatchedR28.0.Feit.G2OriginalPrincipalMatchedR28.point_label_realization" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalMatchedR28.label_realization
feit_assert_only_standard_axioms Feit.G2OriginalPrincipalMatchedR28.principal_realization
feit_assert_module_axioms Feit.G2OriginalPrincipalMatchedR28
