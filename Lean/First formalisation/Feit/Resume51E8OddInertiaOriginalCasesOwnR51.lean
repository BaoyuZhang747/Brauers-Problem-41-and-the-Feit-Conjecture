import Feit.AxiomGate
import Feit.E8OddInertiaOriginalCasesR51

/-! First new-only audit of original E8 odd-inertia type and residue routing. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E8OddInertiaOriginalCasesR51.original_node_cases,
      `Feit.E8OddInertiaOriginalCasesR51.original_prime_residues,
      `Feit.E8OddInertiaOriginalCasesR51.original_one_power,
      `Feit.E8OddInertiaOriginalCasesR51.original_minus_one_even_power,
      `Feit.E8OddInertiaOriginalCasesR51.original_minus_one_odd_power,
      `Feit.E8OddInertiaOriginalCasesR51.original_split_e6a2_cases,
      `Feit.E8OddInertiaOriginalCasesR51.original_nonsplit_e6a2_cases] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8OddInertiaOriginalCasesR51
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalCasesR51.original_node_cases
feit_report_type Feit.E8OddInertiaOriginalCasesR51.original_node_cases
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalCasesR51.original_prime_residues
feit_report_type Feit.E8OddInertiaOriginalCasesR51.original_prime_residues
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalCasesR51.original_one_power
feit_report_type Feit.E8OddInertiaOriginalCasesR51.original_one_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalCasesR51.original_minus_one_even_power
feit_report_type Feit.E8OddInertiaOriginalCasesR51.original_minus_one_even_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalCasesR51.original_minus_one_odd_power
feit_report_type Feit.E8OddInertiaOriginalCasesR51.original_minus_one_odd_power
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalCasesR51.original_split_e6a2_cases
feit_report_type Feit.E8OddInertiaOriginalCasesR51.original_split_e6a2_cases
feit_assert_no_direct_conclusion_hypothesis Feit.E8OddInertiaOriginalCasesR51.original_nonsplit_e6a2_cases
feit_report_type Feit.E8OddInertiaOriginalCasesR51.original_nonsplit_e6a2_cases
#print Feit.E8OddInertiaOriginalCasesR51.original_nonsplit_e6a2_cases

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8OddInertiaOriginalCasesR51
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
