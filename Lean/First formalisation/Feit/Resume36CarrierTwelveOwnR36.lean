import Feit.AxiomGate
import Feit.FixedCoverCarrierLineR36
import Feit.FixedCoverCarrierOriginalR36
import Feit.FixedCoverCarrierScalarR36

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.FixedCoverCarrierLineR36.productEquiv_apply
  unless declaration.toString == "Feit.FixedCoverCarrierLineR36.productEquiv_apply" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierLineR36.lower_line
  unless declaration.toString == "Feit.FixedCoverCarrierLineR36.lower_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierLineR36.upper_range
  unless declaration.toString == "Feit.FixedCoverCarrierLineR36.upper_range" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierLineR36.upper_line
  unless declaration.toString == "Feit.FixedCoverCarrierLineR36.upper_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.FixedCoverCarrierOriginalR36 `Feit.FixedCoverCarrierOriginalR36.two_cases
  unless declaration.toString == "_private.Feit.FixedCoverCarrierOriginalR36.0.Feit.FixedCoverCarrierOriginalR36.two_cases" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierOriginalR36.centre_two_fixed
  unless declaration.toString == "Feit.FixedCoverCarrierOriginalR36.centre_two_fixed" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierOriginalR36.original_carrier
  unless declaration.toString == "Feit.FixedCoverCarrierOriginalR36.original_carrier" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierScalarR36.centralizer_normal
  unless declaration.toString == "Feit.FixedCoverCarrierScalarR36.centralizer_normal" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierScalarR36.central_line
  unless declaration.toString == "Feit.FixedCoverCarrierScalarR36.central_line" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierScalarR36.normalized_scalar
  unless declaration.toString == "Feit.FixedCoverCarrierScalarR36.normalized_scalar" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierLineR36.productEquiv
  unless declaration.toString == "Feit.FixedCoverCarrierLineR36.productEquiv" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierLineR36.upperEmbedding
  unless declaration.toString == "Feit.FixedCoverCarrierLineR36.upperEmbedding" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.FixedCoverCarrierLineR36, `Feit.FixedCoverCarrierOriginalR36, `Feit.FixedCoverCarrierScalarR36] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.FixedCoverCarrierLineR36.productEquiv_apply
feit_assert_no_direct_conclusion_hypothesis Feit.FixedCoverCarrierLineR36.lower_line
feit_assert_no_direct_conclusion_hypothesis Feit.FixedCoverCarrierLineR36.upper_range
feit_assert_no_direct_conclusion_hypothesis Feit.FixedCoverCarrierLineR36.upper_line
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.FixedCoverCarrierOriginalR36 `Feit.FixedCoverCarrierOriginalR36.two_cases
  unless declaration.toString == "_private.Feit.FixedCoverCarrierOriginalR36.0.Feit.FixedCoverCarrierOriginalR36.two_cases" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.FixedCoverCarrierOriginalR36.centre_two_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.FixedCoverCarrierOriginalR36.original_carrier
feit_assert_no_direct_conclusion_hypothesis Feit.FixedCoverCarrierScalarR36.centralizer_normal
feit_assert_no_direct_conclusion_hypothesis Feit.FixedCoverCarrierScalarR36.central_line
feit_assert_no_direct_conclusion_hypothesis Feit.FixedCoverCarrierScalarR36.normalized_scalar
run_cmd do
  let declaration := `Feit.FixedCoverCarrierLineR36.productEquiv
  unless declaration.toString == "Feit.FixedCoverCarrierLineR36.productEquiv" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierLineR36.lower_line
  unless declaration.toString == "Feit.FixedCoverCarrierLineR36.lower_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierLineR36.upperEmbedding
  unless declaration.toString == "Feit.FixedCoverCarrierLineR36.upperEmbedding" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierLineR36.upper_line
  unless declaration.toString == "Feit.FixedCoverCarrierLineR36.upper_line" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierOriginalR36.original_carrier
  unless declaration.toString == "Feit.FixedCoverCarrierOriginalR36.original_carrier" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.FixedCoverCarrierScalarR36.normalized_scalar
  unless declaration.toString == "Feit.FixedCoverCarrierScalarR36.normalized_scalar" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.FixedCoverCarrierLineR36.productEquiv"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.FixedCoverCarrierLineR36.productEquiv
run_cmd do
  logInfo "FEIT_BODY_END Feit.FixedCoverCarrierLineR36.productEquiv"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.FixedCoverCarrierLineR36.upperEmbedding"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.FixedCoverCarrierLineR36.upperEmbedding
run_cmd do
  logInfo "FEIT_BODY_END Feit.FixedCoverCarrierLineR36.upperEmbedding"
feit_assert_only_standard_axioms Feit.FixedCoverCarrierLineR36.productEquiv_apply
feit_assert_only_standard_axioms Feit.FixedCoverCarrierLineR36.lower_line
feit_assert_only_standard_axioms Feit.FixedCoverCarrierLineR36.upper_range
feit_assert_only_standard_axioms Feit.FixedCoverCarrierLineR36.upper_line
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.FixedCoverCarrierOriginalR36 `Feit.FixedCoverCarrierOriginalR36.two_cases
  unless declaration.toString == "_private.Feit.FixedCoverCarrierOriginalR36.0.Feit.FixedCoverCarrierOriginalR36.two_cases" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.FixedCoverCarrierOriginalR36.centre_two_fixed
feit_assert_only_standard_axioms Feit.FixedCoverCarrierOriginalR36.original_carrier
feit_assert_only_standard_axioms Feit.FixedCoverCarrierScalarR36.centralizer_normal
feit_assert_only_standard_axioms Feit.FixedCoverCarrierScalarR36.central_line
feit_assert_only_standard_axioms Feit.FixedCoverCarrierScalarR36.normalized_scalar
feit_assert_only_standard_axioms Feit.FixedCoverCarrierLineR36.productEquiv
feit_assert_only_standard_axioms Feit.FixedCoverCarrierLineR36.upperEmbedding
feit_assert_module_axioms Feit.FixedCoverCarrierLineR36
feit_assert_module_axioms Feit.FixedCoverCarrierOriginalR36
feit_assert_module_axioms Feit.FixedCoverCarrierScalarR36
