import Feit.AxiomGate
import Feit.TitsOriginalFixedSourceR44
import Feit.TitsOriginalMovedRowsR44
import Feit.TitsOriginalAllRowsR44
import Feit.TitsOriginalFixedWitnessR44
import Feit.TitsOriginalMovedWitnessR44
import Feit.TitsOriginalPropositionR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false

/-! New R44 Tits connections only: six modules, 27 selected values, 26 direct-premise controls, 13
reported types. The retained odd-value alias has zero mathematical credit;
its exact constant value is kernel checked. Types may elide deep terms.
This gate checks placeholders/axioms/direct premises, not source dictionary
inhabitation or an unconditional ATLAS/group-classification theorem.
No earlier G2/F4, R43, or R37 audit is replayed. -/
run_cmd do
  for declaration in #[`Feit.TitsOriginalFixedSourceR44.innerEquiv, `Feit.TitsOriginalFixedSourceR44.inner_nonabelian, `Feit.TitsOriginalFixedSourceR44.innerCharacter, `Feit.TitsOriginalFixedSourceR44.extension_on_inner, `Feit.TitsOriginalFixedSourceR44.extension_invariant, `Feit.TitsOriginalFixedSourceR44.original_cyclic_fixed_relation, `Feit.TitsOriginalFixedSourceR44.original_gaussian_fixed_relation, `Feit.TitsOriginalMovedRowsR44.rowKind, `Feit.TitsOriginalMovedRowsR44.outsideRow, `Feit.TitsOriginalMovedRowsR44.moved_row_changes, `Feit.TitsOriginalMovedRowsR44.row_census, `Feit.TitsOriginalMovedRowsR44.LiteralField, `Feit.TitsOriginalMovedRowsR44.original_moved_stabilizer, `Feit.TitsOriginalMovedRowsR44.original_moved_relation, `Feit.TitsOriginalAllRowsR44.original_all_twenty_two, `Feit.TitsOriginalFixedWitnessR44.FixedWitness, `Feit.TitsOriginalFixedWitnessR44.retained_odd_value, `Feit.TitsOriginalFixedWitnessR44.original_cyclic_witness, `Feit.TitsOriginalFixedWitnessR44.original_gaussian_witness, `Feit.TitsOriginalFixedWitnessR44.same_lower_restriction, `Feit.TitsOriginalFixedWitnessR44.original_fixed_witness_and_relation, `Feit.TitsOriginalMovedWitnessR44.MovedWitness, `Feit.TitsOriginalMovedWitnessR44.original_inner_witness, `Feit.TitsOriginalMovedWitnessR44.original_moved_witness, `Feit.TitsOriginalPropositionR44.of_moved, `Feit.TitsOriginalPropositionR44.of_fixed, `Feit.TitsOriginalPropositionR44.original_all_twenty_two_proposition] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.TitsOriginalFixedSourceR44
feit_assert_module_axioms Feit.TitsOriginalMovedRowsR44
feit_assert_module_axioms Feit.TitsOriginalAllRowsR44
feit_assert_module_axioms Feit.TitsOriginalFixedWitnessR44
feit_assert_module_axioms Feit.TitsOriginalMovedWitnessR44
feit_assert_module_axioms Feit.TitsOriginalPropositionR44

feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedSourceR44.innerEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedSourceR44.inner_nonabelian
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedSourceR44.innerCharacter
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedSourceR44.extension_on_inner
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedSourceR44.extension_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedSourceR44.original_cyclic_fixed_relation
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedSourceR44.original_gaussian_fixed_relation
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalMovedRowsR44.rowKind
-- outsideRow : Fin22 -> Fin22 is an ordinary data permutation, not a theorem
-- taking its desired conclusion as a premise. Structural/axiom/inventory checks remain.
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalMovedRowsR44.moved_row_changes
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalMovedRowsR44.row_census
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalMovedRowsR44.LiteralField
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalMovedRowsR44.original_moved_stabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalMovedRowsR44.original_moved_relation
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalAllRowsR44.original_all_twenty_two
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedWitnessR44.FixedWitness
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedWitnessR44.retained_odd_value
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedWitnessR44.original_cyclic_witness
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedWitnessR44.original_gaussian_witness
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedWitnessR44.same_lower_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalFixedWitnessR44.original_fixed_witness_and_relation
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalMovedWitnessR44.MovedWitness
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalMovedWitnessR44.original_inner_witness
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalMovedWitnessR44.original_moved_witness
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalPropositionR44.of_moved
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalPropositionR44.of_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TitsOriginalPropositionR44.original_all_twenty_two_proposition

feit_report_type Feit.TitsOriginalMovedRowsR44.outsideRow
feit_report_type Feit.TitsOriginalMovedRowsR44.row_census
feit_report_type Feit.TitsOriginalAllRowsR44.original_all_twenty_two
feit_report_type Feit.TitsOriginalFixedWitnessR44.original_cyclic_witness
feit_report_type Feit.TitsOriginalFixedWitnessR44.original_gaussian_witness
feit_report_type Feit.TitsOriginalMovedWitnessR44.original_moved_witness
feit_report_type Feit.TitsOriginalPropositionR44.OriginalConclusion.original_embedding
feit_report_type Feit.TitsOriginalPropositionR44.OriginalConclusion.upper_restriction
feit_report_type Feit.TitsOriginalPropositionR44.OriginalConclusion.lower_restriction
feit_report_type Feit.TitsOriginalPropositionR44.OriginalConclusion.geometry
feit_report_type Feit.TitsOriginalPropositionR44.OriginalConclusion.upper_field
feit_report_type Feit.TitsOriginalPropositionR44.OriginalConclusion.lower_field
feit_report_type Feit.TitsOriginalPropositionR44.original_all_twenty_two_proposition

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TitsOriginalFixedSourceR44, `Feit.TitsOriginalMovedRowsR44, `Feit.TitsOriginalAllRowsR44, `Feit.TitsOriginalFixedWitnessR44, `Feit.TitsOriginalMovedWitnessR44, `Feit.TitsOriginalPropositionR44] do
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
