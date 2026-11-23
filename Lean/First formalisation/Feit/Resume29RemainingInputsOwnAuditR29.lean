import Feit.AxiomGate
import Feit.OriginalAdjointQuotientInputR29
import Feit.OriginalHarishChandraFrobeniusRootInputR29

open Lean Meta Elab Command
set_option pp.maxSteps 2000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

run_cmd do
  let declaration := `Feit.OriginalAdjointQuotientInputR29.Input
  unless declaration.toString == "Feit.OriginalAdjointQuotientInputR29.Input" do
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
  let declaration := `Feit.OriginalHarishChandraFrobeniusRootInputR29.Input
  unless declaration.toString == "Feit.OriginalHarishChandraFrobeniusRootInputR29.Input" do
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
  for moduleName in #[`Feit.OriginalAdjointQuotientInputR29, `Feit.OriginalHarishChandraFrobeniusRootInputR29] do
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
feit_report_type Feit.OriginalAdjointQuotientInputR29.Input
feit_report_type Feit.OriginalHarishChandraFrobeniusRootInputR29.Input
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OriginalAdjointQuotientInputR29.Input"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.OriginalAdjointQuotientInputR29.Input
run_cmd do
  logInfo "FEIT_BODY_END Feit.OriginalAdjointQuotientInputR29.Input"
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.OriginalHarishChandraFrobeniusRootInputR29.Input"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.OriginalHarishChandraFrobeniusRootInputR29.Input
run_cmd do
  logInfo "FEIT_BODY_END Feit.OriginalHarishChandraFrobeniusRootInputR29.Input"
feit_assert_only_standard_axioms Feit.OriginalAdjointQuotientInputR29.Input
feit_assert_only_standard_axioms Feit.OriginalHarishChandraFrobeniusRootInputR29.Input
feit_assert_module_axioms Feit.OriginalAdjointQuotientInputR29
feit_assert_module_axioms Feit.OriginalHarishChandraFrobeniusRootInputR29
