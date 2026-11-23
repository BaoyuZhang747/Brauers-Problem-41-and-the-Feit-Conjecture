import Feit.AxiomGate
import Feit.E8InvertedOriginalCentralTwistR50

/-! Focused audit of new E8 same-central-parameter period and two
covariance deductions. Original root/central-duality source applicability
remains separately reviewed. Limited direct controls do not prove it.
No old imported proof audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8InvertedOriginalCentralTwistR50.original_twist_period,
      `Feit.E8InvertedOriginalCentralTwistR50.original_twist_positive_field,
      `Feit.E8InvertedOriginalCentralTwistR50.original_twist_opposition] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8InvertedOriginalCentralTwistR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalCentralTwistR50.original_twist_period
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalCentralTwistR50.original_twist_positive_field
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalCentralTwistR50.original_twist_opposition
feit_report_type Feit.E8InvertedOriginalCentralTwistR50.original_twist_period
feit_report_type Feit.E8InvertedOriginalCentralTwistR50.original_twist_positive_field
feit_report_type Feit.E8InvertedOriginalCentralTwistR50.original_twist_opposition

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8InvertedOriginalCentralTwistR50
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
