import Feit.AxiomGate
import Feit.B3UnitaryOddUpperR44
import Feit.B3UnitaryFromOddSourceR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Two new-only unitary constructed-upper declarations. Printed types may abbreviate
deep terms; structural checks inspect serialized expressions. This adds no
source-applicability or whole-family credit. -/

run_cmd do
  for declaration in #[`Feit.B3UnitaryOddUpperR44.exists_same_field_upper, `Feit.B3UnitaryFromOddSourceR44.original_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3UnitaryOddUpperR44
feit_assert_module_axioms Feit.B3UnitaryFromOddSourceR44

feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryOddUpperR44.exists_same_field_upper
feit_report_type Feit.B3UnitaryOddUpperR44.exists_same_field_upper
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFromOddSourceR44.original_matched
feit_report_type Feit.B3UnitaryFromOddSourceR44.original_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3UnitaryOddUpperR44, `Feit.B3UnitaryFromOddSourceR44] do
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
