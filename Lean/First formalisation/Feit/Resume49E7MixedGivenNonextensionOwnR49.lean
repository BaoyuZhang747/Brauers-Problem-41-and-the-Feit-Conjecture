import Feit.AxiomGate
import Feit.E7MixedGivenNonextensionR49

/-! New-only generic given-parent nonextension audit. Hypothesis(i)
nontrivial quotient line and exchange imply nonfixity by retained torsor
freeness, then the literal ambient obstruction applies. No earlier
nonextension audit or family source replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedGivenNonextensionR49.exchanged_extension_not_fixed,
      `Feit.E7MixedGivenNonextensionR49.given_parent_not_fixed,
      `Feit.E7MixedGivenNonextensionR49.given_parent_no_ambient_extension] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedGivenNonextensionR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedGivenNonextensionR49.exchanged_extension_not_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedGivenNonextensionR49.given_parent_not_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedGivenNonextensionR49.given_parent_no_ambient_extension
feit_report_type Feit.E7MixedGivenNonextensionR49.exchanged_extension_not_fixed
feit_report_type Feit.E7MixedGivenNonextensionR49.given_parent_not_fixed
feit_report_type Feit.E7MixedGivenNonextensionR49.given_parent_no_ambient_extension
#print Feit.E7MixedGivenNonextensionR49.exchanged_extension_not_fixed
#print Feit.E7MixedGivenNonextensionR49.given_parent_no_ambient_extension

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7MixedGivenNonextensionR49] do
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
