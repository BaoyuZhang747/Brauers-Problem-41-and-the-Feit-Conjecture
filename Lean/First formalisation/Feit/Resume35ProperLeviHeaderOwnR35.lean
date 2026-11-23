import Feit.AxiomGate
import Feit.ExceptionalProperLeviOriginalHeaderR35

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.ExceptionalProperLeviOriginalConclusionR34.RawOriginalData
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalConclusionR34.RawOriginalData" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviOriginalConclusionR34.InnerPartContained
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalConclusionR34.InnerPartContained" do
    throwError "Exact structural name mismatch"
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected value {declaration}"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !value.hasSorry do
    throwError "Selected serialized expression contains sorry: {declaration}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviOriginalConclusionR34.Statement
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalConclusionR34.Statement" do
    throwError "Exact structural name mismatch"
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
  for moduleName in #[`Feit.ExceptionalProperLeviOriginalHeaderR35] do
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
  let declaration := `Feit.ExceptionalProperLeviOriginalConclusionR34.RawOriginalData
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalConclusionR34.RawOriginalData" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviOriginalConclusionR34.InnerPartContained
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalConclusionR34.InnerPartContained" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  let declaration := `Feit.ExceptionalProperLeviOriginalConclusionR34.Statement
  unless declaration.toString == "Feit.ExceptionalProperLeviOriginalConclusionR34.Statement" do
    throwError "Exact compact type name mismatch"
  liftTermElabM do
    let info ← getConstInfo declaration
    withOptions (fun options => ((((((options.setBool `pp.deepTerms true).setBool `pp.all false).setBool `pp.explicit false).setBool `pp.proofs false).setBool `pp.fullNames false).setBool `pp.notation true)) do
      logInfo m!"FEIT_DECLARATION_TYPE {declaration}: {info.type}"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ExceptionalProperLeviOriginalConclusionR34.RawOriginalData"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ExceptionalProperLeviOriginalConclusionR34.RawOriginalData
run_cmd do
  logInfo "FEIT_BODY_END Feit.ExceptionalProperLeviOriginalConclusionR34.RawOriginalData"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ExceptionalProperLeviOriginalConclusionR34.InnerPartContained"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ExceptionalProperLeviOriginalConclusionR34.InnerPartContained
run_cmd do
  logInfo "FEIT_BODY_END Feit.ExceptionalProperLeviOriginalConclusionR34.InnerPartContained"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.ExceptionalProperLeviOriginalConclusionR34.Statement"
set_option pp.deepTerms true in
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
set_option pp.proofs false in
set_option pp.all false in
#print Feit.ExceptionalProperLeviOriginalConclusionR34.Statement
run_cmd do
  logInfo "FEIT_BODY_END Feit.ExceptionalProperLeviOriginalConclusionR34.Statement"
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviOriginalConclusionR34.RawOriginalData
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviOriginalConclusionR34.InnerPartContained
feit_assert_only_standard_axioms Feit.ExceptionalProperLeviOriginalConclusionR34.Statement
feit_assert_module_axioms Feit.ExceptionalProperLeviOriginalHeaderR35
