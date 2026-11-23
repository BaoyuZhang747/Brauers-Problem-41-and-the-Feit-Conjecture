import Feit.AxiomGate
import Feit.F4RationalCuspidalConclusionR32
import Feit.F4RationalCuspidalRawConclusionR32

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.F4RationalCuspidalConclusionR32.Internal.from_local_families
  unless declaration.toString == "Feit.F4RationalCuspidalConclusionR32.Internal.from_local_families" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalRawConclusionR32 `Feit.F4RationalCuspidalRawConclusionR32.factors_exist
  unless declaration.toString == "_private.Feit.F4RationalCuspidalRawConclusionR32.0.Feit.F4RationalCuspidalRawConclusionR32.factors_exist" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalRawConclusionR32.factors_spec
  unless declaration.toString == "Feit.F4RationalCuspidalRawConclusionR32.factors_spec" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalRawConclusionR32 `Feit.F4RationalCuspidalRawConclusionR32.root_exists
  unless declaration.toString == "_private.Feit.F4RationalCuspidalRawConclusionR32.0.Feit.F4RationalCuspidalRawConclusionR32.root_exists" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalRawConclusionR32.root_spec
  unless declaration.toString == "Feit.F4RationalCuspidalRawConclusionR32.root_spec" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalRawConclusionR32.Internal.from_full_weight_families
  unless declaration.toString == "Feit.F4RationalCuspidalRawConclusionR32.Internal.from_full_weight_families" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalRawConclusionR32 `Feit.F4RationalCuspidalRawConclusionR32.original_finish
  unless declaration.toString == "_private.Feit.F4RationalCuspidalRawConclusionR32.0.Feit.F4RationalCuspidalRawConclusionR32.original_finish" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalConclusionR32.Internal.completionCharZero
  unless declaration.toString == "Feit.F4RationalCuspidalConclusionR32.Internal.completionCharZero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalConclusionR32.Internal.closureCharZero
  unless declaration.toString == "Feit.F4RationalCuspidalConclusionR32.Internal.closureCharZero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalConclusionR32.from_local_families
  unless declaration.toString == "Feit.F4RationalCuspidalConclusionR32.from_local_families" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalRawConclusionR32.factors
  unless declaration.toString == "Feit.F4RationalCuspidalRawConclusionR32.factors" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalRawConclusionR32.root
  unless declaration.toString == "Feit.F4RationalCuspidalRawConclusionR32.root" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalRawConclusionR32.Internal.completionCharZero
  unless declaration.toString == "Feit.F4RationalCuspidalRawConclusionR32.Internal.completionCharZero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalRawConclusionR32.Internal.closureCharZero
  unless declaration.toString == "Feit.F4RationalCuspidalRawConclusionR32.Internal.closureCharZero" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalRawConclusionR32.from_full_weight_families
  unless declaration.toString == "Feit.F4RationalCuspidalRawConclusionR32.from_full_weight_families" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.F4RationalCuspidalConclusionR32, `Feit.F4RationalCuspidalRawConclusionR32] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalConclusionR32.Internal.from_local_families
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalRawConclusionR32 `Feit.F4RationalCuspidalRawConclusionR32.factors_exist
  unless declaration.toString == "_private.Feit.F4RationalCuspidalRawConclusionR32.0.Feit.F4RationalCuspidalRawConclusionR32.factors_exist" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalRawConclusionR32.factors_spec
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalRawConclusionR32 `Feit.F4RationalCuspidalRawConclusionR32.root_exists
  unless declaration.toString == "_private.Feit.F4RationalCuspidalRawConclusionR32.0.Feit.F4RationalCuspidalRawConclusionR32.root_exists" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalRawConclusionR32.root_spec
feit_assert_no_direct_conclusion_hypothesis Feit.F4RationalCuspidalRawConclusionR32.Internal.from_full_weight_families
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalRawConclusionR32 `Feit.F4RationalCuspidalRawConclusionR32.original_finish
  unless declaration.toString == "_private.Feit.F4RationalCuspidalRawConclusionR32.0.Feit.F4RationalCuspidalRawConclusionR32.original_finish" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
run_cmd do
  let declaration := `Feit.F4RationalCuspidalConclusionR32.from_local_families
  unless declaration.toString == "Feit.F4RationalCuspidalConclusionR32.from_local_families" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.F4RationalCuspidalRawConclusionR32.from_full_weight_families
  unless declaration.toString == "Feit.F4RationalCuspidalRawConclusionR32.from_full_weight_families" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
feit_assert_only_standard_axioms Feit.F4RationalCuspidalConclusionR32.Internal.from_local_families
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalRawConclusionR32 `Feit.F4RationalCuspidalRawConclusionR32.factors_exist
  unless declaration.toString == "_private.Feit.F4RationalCuspidalRawConclusionR32.0.Feit.F4RationalCuspidalRawConclusionR32.factors_exist" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4RationalCuspidalRawConclusionR32.factors_spec
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalRawConclusionR32 `Feit.F4RationalCuspidalRawConclusionR32.root_exists
  unless declaration.toString == "_private.Feit.F4RationalCuspidalRawConclusionR32.0.Feit.F4RationalCuspidalRawConclusionR32.root_exists" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4RationalCuspidalRawConclusionR32.root_spec
feit_assert_only_standard_axioms Feit.F4RationalCuspidalRawConclusionR32.Internal.from_full_weight_families
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.F4RationalCuspidalRawConclusionR32 `Feit.F4RationalCuspidalRawConclusionR32.original_finish
  unless declaration.toString == "_private.Feit.F4RationalCuspidalRawConclusionR32.0.Feit.F4RationalCuspidalRawConclusionR32.original_finish" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.F4RationalCuspidalConclusionR32.Internal.completionCharZero
feit_assert_only_standard_axioms Feit.F4RationalCuspidalConclusionR32.Internal.closureCharZero
feit_assert_only_standard_axioms Feit.F4RationalCuspidalConclusionR32.from_local_families
feit_assert_only_standard_axioms Feit.F4RationalCuspidalRawConclusionR32.factors
feit_assert_only_standard_axioms Feit.F4RationalCuspidalRawConclusionR32.root
feit_assert_only_standard_axioms Feit.F4RationalCuspidalRawConclusionR32.Internal.completionCharZero
feit_assert_only_standard_axioms Feit.F4RationalCuspidalRawConclusionR32.Internal.closureCharZero
feit_assert_only_standard_axioms Feit.F4RationalCuspidalRawConclusionR32.from_full_weight_families
feit_assert_module_axioms Feit.F4RationalCuspidalConclusionR32
feit_assert_module_axioms Feit.F4RationalCuspidalRawConclusionR32
