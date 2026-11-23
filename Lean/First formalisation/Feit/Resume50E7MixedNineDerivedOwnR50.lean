import Feit.AxiomGate
import Feit.E7OrderSixOriginalMixedDerivedR50

/-! New-only original mixed-nine derived-group application audit. One stored
final theorem, one limited direct-conclusion control, one module gate/inventory
and one qualified20k type report. Exact sqrt(3), original basic-set source
application and subsequent universal-cover/full actor transport remain separate.
No previous scalar, field, phase or original geometry audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7OrderSixOriginalMixedDerivedR50.original_mixed_nine_on_derived] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderSixOriginalMixedDerivedR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderSixOriginalMixedDerivedR50.original_mixed_nine_on_derived
feit_report_type Feit.E7OrderSixOriginalMixedDerivedR50.original_mixed_nine_on_derived

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderSixOriginalMixedDerivedR50] do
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
