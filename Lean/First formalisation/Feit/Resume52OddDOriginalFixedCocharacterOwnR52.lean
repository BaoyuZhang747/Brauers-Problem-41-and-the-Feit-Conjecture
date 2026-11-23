import Feit.AxiomGate
import Feit.ImportedFiniteHyperplaneR52
import Feit.OddDOriginalFixedCocharacterR52

/-! First new-only audit of the exact reused upstream hyperplane declarations
and the original fixed-cocharacter caller. No earlier native audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.ImportedFiniteHyperplaneR52.Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt,
      `Feit.ImportedFiniteHyperplaneR52.Submodule.exists_forall_notMem_of_forall_ne_top,
      `Feit.ImportedFiniteHyperplaneR52.Module.Dual.exists_forall_ne_zero_of_forall_exists,
      `Feit.ImportedFiniteHyperplaneR52.Module.Dual.exists_forall_mem_ne_zero_of_forall_exists,
      `Feit.OddDOriginalFixedCocharacterR52.exists_original_fixed_regular_cocharacter] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ImportedFiniteHyperplaneR52
feit_assert_module_axioms Feit.OddDOriginalFixedCocharacterR52
feit_assert_no_direct_conclusion_hypothesis Feit.ImportedFiniteHyperplaneR52.Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt
feit_report_type Feit.ImportedFiniteHyperplaneR52.Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt
#print Feit.ImportedFiniteHyperplaneR52.Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt
feit_assert_no_direct_conclusion_hypothesis Feit.ImportedFiniteHyperplaneR52.Submodule.exists_forall_notMem_of_forall_ne_top
feit_report_type Feit.ImportedFiniteHyperplaneR52.Submodule.exists_forall_notMem_of_forall_ne_top
#print Feit.ImportedFiniteHyperplaneR52.Submodule.exists_forall_notMem_of_forall_ne_top
feit_assert_no_direct_conclusion_hypothesis Feit.ImportedFiniteHyperplaneR52.Module.Dual.exists_forall_ne_zero_of_forall_exists
feit_report_type Feit.ImportedFiniteHyperplaneR52.Module.Dual.exists_forall_ne_zero_of_forall_exists
#print Feit.ImportedFiniteHyperplaneR52.Module.Dual.exists_forall_ne_zero_of_forall_exists
feit_assert_no_direct_conclusion_hypothesis Feit.ImportedFiniteHyperplaneR52.Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
feit_report_type Feit.ImportedFiniteHyperplaneR52.Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
#print Feit.ImportedFiniteHyperplaneR52.Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalFixedCocharacterR52.exists_original_fixed_regular_cocharacter
feit_report_type Feit.OddDOriginalFixedCocharacterR52.exists_original_fixed_regular_cocharacter
#print Feit.OddDOriginalFixedCocharacterR52.exists_original_fixed_regular_cocharacter

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ImportedFiniteHyperplaneR52, `Feit.OddDOriginalFixedCocharacterR52] do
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
