import Feit.AxiomGate
import Feit.HarishChandraAverageExtensionR32
import Feit.CyclotomicNormOriginalGeneratorR32

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.HarishChandraAverageExtensionR32 `Feit.HarishChandraAverageExtensionR32.exists_extension_of_pairing
  unless declaration.toString == "_private.Feit.HarishChandraAverageExtensionR32.0.Feit.HarishChandraAverageExtensionR32.exists_extension_of_pairing" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.HarishChandraAverageExtensionR32.average_extension
  unless declaration.toString == "Feit.HarishChandraAverageExtensionR32.average_extension" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CyclotomicNormOriginalGeneratorR32 `Feit.CyclotomicNormOriginalGeneratorR32.exponent_eq_of_root_action
  unless declaration.toString == "_private.Feit.CyclotomicNormOriginalGeneratorR32.0.Feit.CyclotomicNormOriginalGeneratorR32.exponent_eq_of_root_action" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclotomicNormOriginalGeneratorR32.eq_automorphism_of_root_actions
  unless declaration.toString == "Feit.CyclotomicNormOriginalGeneratorR32.eq_automorphism_of_root_actions" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.CyclotomicNormOriginalGeneratorR32.original_galois_generator
  unless declaration.toString == "Feit.CyclotomicNormOriginalGeneratorR32.original_galois_generator" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.HarishChandraAverageExtensionR32, `Feit.CyclotomicNormOriginalGeneratorR32] do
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
  let declaration := Lean.mkPrivateNameCore `Feit.HarishChandraAverageExtensionR32 `Feit.HarishChandraAverageExtensionR32.exists_extension_of_pairing
  unless declaration.toString == "_private.Feit.HarishChandraAverageExtensionR32.0.Feit.HarishChandraAverageExtensionR32.exists_extension_of_pairing" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.HarishChandraAverageExtensionR32.average_extension
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CyclotomicNormOriginalGeneratorR32 `Feit.CyclotomicNormOriginalGeneratorR32.exponent_eq_of_root_action
  unless declaration.toString == "_private.Feit.CyclotomicNormOriginalGeneratorR32.0.Feit.CyclotomicNormOriginalGeneratorR32.exponent_eq_of_root_action" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_no_direct_conclusion_hypothesis $target))
feit_assert_no_direct_conclusion_hypothesis Feit.CyclotomicNormOriginalGeneratorR32.eq_automorphism_of_root_actions
feit_assert_no_direct_conclusion_hypothesis Feit.CyclotomicNormOriginalGeneratorR32.original_galois_generator
run_cmd do
  let declaration := `Feit.HarishChandraAverageExtensionR32.average_extension
  unless declaration.toString == "Feit.HarishChandraAverageExtensionR32.average_extension" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.CyclotomicNormOriginalGeneratorR32.original_galois_generator
  unless declaration.toString == "Feit.CyclotomicNormOriginalGeneratorR32.original_galois_generator" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.HarishChandraAverageExtensionR32 `Feit.HarishChandraAverageExtensionR32.exists_extension_of_pairing
  unless declaration.toString == "_private.Feit.HarishChandraAverageExtensionR32.0.Feit.HarishChandraAverageExtensionR32.exists_extension_of_pairing" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.HarishChandraAverageExtensionR32.average_extension
run_cmd do
  let declaration := Lean.mkPrivateNameCore `Feit.CyclotomicNormOriginalGeneratorR32 `Feit.CyclotomicNormOriginalGeneratorR32.exponent_eq_of_root_action
  unless declaration.toString == "_private.Feit.CyclotomicNormOriginalGeneratorR32.0.Feit.CyclotomicNormOriginalGeneratorR32.exponent_eq_of_root_action" do
    throwError "Exact private-name reconstruction mismatch"
  unless (← Lean.getEnv).contains declaration do
    throwError "Missing exact private declaration {declaration}"
  let target := Lean.mkIdent declaration
  Lean.Elab.Command.elabCommand (← `(feit_assert_only_standard_axioms $target))
feit_assert_only_standard_axioms Feit.CyclotomicNormOriginalGeneratorR32.eq_automorphism_of_root_actions
feit_assert_only_standard_axioms Feit.CyclotomicNormOriginalGeneratorR32.original_galois_generator
feit_assert_module_axioms Feit.HarishChandraAverageExtensionR32
feit_assert_module_axioms Feit.CyclotomicNormOriginalGeneratorR32
