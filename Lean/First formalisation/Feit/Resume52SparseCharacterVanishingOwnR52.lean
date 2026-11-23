import Feit.AxiomGate
import Feit.SparseCharacterVanishingR52

/-! First new-only audit of the finite sparse-character analytic lemma.
No cached Mathlib or inherited Feit declaration is re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.SparseCharacterVanishingR52.characterSum,
      `Feit.SparseCharacterVanishingR52.coefficient_recovery,
      `Feit.SparseCharacterVanishingR52.sparse_zero_of_orthogonal,
      `Feit.SparseCharacterVanishingR52.sparse_character_zero] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.SparseCharacterVanishingR52
feit_report_type Feit.SparseCharacterVanishingR52.characterSum
feit_assert_no_direct_conclusion_hypothesis Feit.SparseCharacterVanishingR52.coefficient_recovery
feit_report_type Feit.SparseCharacterVanishingR52.coefficient_recovery
feit_assert_no_direct_conclusion_hypothesis Feit.SparseCharacterVanishingR52.sparse_zero_of_orthogonal
feit_report_type Feit.SparseCharacterVanishingR52.sparse_zero_of_orthogonal
feit_assert_no_direct_conclusion_hypothesis Feit.SparseCharacterVanishingR52.sparse_character_zero
feit_report_type Feit.SparseCharacterVanishingR52.sparse_character_zero

#print Feit.SparseCharacterVanishingR52.characterSum
#print Feit.SparseCharacterVanishingR52.coefficient_recovery
#print Feit.SparseCharacterVanishingR52.sparse_zero_of_orthogonal
#print Feit.SparseCharacterVanishingR52.sparse_character_zero

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.SparseCharacterVanishingR52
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
