import Feit.AxiomGate
import Feit.EvenDOriginalFiniteLeviProperR49
import Feit.EvenDOriginalRationalLeviProperR49

/-! New-only finite properness join: four serialized theorem values and
limited controls, two module gates/inventories and three qualified type
reports. Same original rational subgroup/root/order source applicability
remains explicit. No prior algebraic Levi or graph audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalFiniteLeviProperR49.original_missing_positive_root,
    `Feit.EvenDOriginalFiniteLeviProperR49.original_positive_root_count_lt,
    `Feit.EvenDOriginalFiniteLeviProperR49.original_finite_rational_Levi_proper,
    `Feit.EvenDOriginalRationalLeviProperR49.original_same_algebraic_and_finite_Levi_proper] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalFiniteLeviProperR49
feit_assert_module_axioms Feit.EvenDOriginalRationalLeviProperR49
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFiniteLeviProperR49.original_missing_positive_root
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFiniteLeviProperR49.original_positive_root_count_lt
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalFiniteLeviProperR49.original_finite_rational_Levi_proper
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalRationalLeviProperR49.original_same_algebraic_and_finite_Levi_proper
feit_report_type Feit.EvenDOriginalFiniteLeviProperR49.original_positive_root_count_lt
feit_report_type Feit.EvenDOriginalFiniteLeviProperR49.original_finite_rational_Levi_proper
feit_report_type Feit.EvenDOriginalRationalLeviProperR49.original_same_algebraic_and_finite_Levi_proper

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalFiniteLeviProperR49,
    `Feit.EvenDOriginalRationalLeviProperR49] do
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
