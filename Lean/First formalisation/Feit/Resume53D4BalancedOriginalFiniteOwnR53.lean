import Feit.AxiomGate
import Feit.D4BalancedOriginalFiniteR53

/-! First new-only audit of the 25 public balanced D4 finite declarations.
Admission requires the exact parent math to have actually passed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.D4BalancedOriginalFiniteR53.Label,
      `Feit.D4BalancedOriginalFiniteR53.Vector,
      `Feit.D4BalancedOriginalFiniteR53.alpha,
      `Feit.D4BalancedOriginalFiniteR53.size,
      `Feit.D4BalancedOriginalFiniteR53.cycleMap,
      `Feit.D4BalancedOriginalFiniteR53.kleinMap,
      `Feit.D4BalancedOriginalFiniteR53.fixedCount,
      `Feit.D4BalancedOriginalFiniteR53.stabilizerCount,
      `Feit.D4BalancedOriginalFiniteR53.exceptionalIndex,
      `Feit.D4BalancedOriginalFiniteR53.weight,
      `Feit.D4BalancedOriginalFiniteR53.mu,
      `Feit.D4BalancedOriginalFiniteR53.removed,
      `Feit.D4BalancedOriginalFiniteR53.cycle_maps_bijective,
      `Feit.D4BalancedOriginalFiniteR53.klein_maps_distinct,
      `Feit.D4BalancedOriginalFiniteR53.klein_maps_bijective,
      `Feit.D4BalancedOriginalFiniteR53.fixed_label_counts,
      `Feit.D4BalancedOriginalFiniteR53.klein_stabilizer_count,
      `Feit.D4BalancedOriginalFiniteR53.exceptional_index,
      `Feit.D4BalancedOriginalFiniteR53.sparse_frame,
      `Feit.D4BalancedOriginalFiniteR53.sparse_root_lattice,
      `Feit.D4BalancedOriginalFiniteR53.sparse_nonzero,
      `Feit.D4BalancedOriginalFiniteR53.sparse_norm,
      `Feit.D4BalancedOriginalFiniteR53.sparse_pairing,
      `Feit.D4BalancedOriginalFiniteR53.removed_pairings,
      `Feit.D4BalancedOriginalFiniteR53.coefficients_fixed] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.D4BalancedOriginalFiniteR53
feit_report_type Feit.D4BalancedOriginalFiniteR53.Label
feit_report_type Feit.D4BalancedOriginalFiniteR53.Vector
feit_report_type Feit.D4BalancedOriginalFiniteR53.alpha
feit_report_type Feit.D4BalancedOriginalFiniteR53.size
feit_report_type Feit.D4BalancedOriginalFiniteR53.cycleMap
feit_report_type Feit.D4BalancedOriginalFiniteR53.kleinMap
feit_report_type Feit.D4BalancedOriginalFiniteR53.fixedCount
feit_report_type Feit.D4BalancedOriginalFiniteR53.stabilizerCount
feit_report_type Feit.D4BalancedOriginalFiniteR53.exceptionalIndex
feit_report_type Feit.D4BalancedOriginalFiniteR53.weight
feit_report_type Feit.D4BalancedOriginalFiniteR53.mu
feit_report_type Feit.D4BalancedOriginalFiniteR53.removed
feit_report_type Feit.D4BalancedOriginalFiniteR53.cycle_maps_bijective
feit_report_type Feit.D4BalancedOriginalFiniteR53.klein_maps_distinct
feit_report_type Feit.D4BalancedOriginalFiniteR53.klein_maps_bijective
feit_report_type Feit.D4BalancedOriginalFiniteR53.fixed_label_counts
feit_report_type Feit.D4BalancedOriginalFiniteR53.klein_stabilizer_count
feit_report_type Feit.D4BalancedOriginalFiniteR53.exceptional_index
feit_report_type Feit.D4BalancedOriginalFiniteR53.sparse_frame
feit_report_type Feit.D4BalancedOriginalFiniteR53.sparse_root_lattice
feit_report_type Feit.D4BalancedOriginalFiniteR53.sparse_nonzero
feit_report_type Feit.D4BalancedOriginalFiniteR53.sparse_norm
feit_report_type Feit.D4BalancedOriginalFiniteR53.sparse_pairing
feit_report_type Feit.D4BalancedOriginalFiniteR53.removed_pairings
feit_report_type Feit.D4BalancedOriginalFiniteR53.coefficients_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.cycle_maps_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.klein_maps_distinct
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.klein_maps_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.fixed_label_counts
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.klein_stabilizer_count
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.exceptional_index
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.sparse_frame
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.sparse_root_lattice
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.sparse_nonzero
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.sparse_norm
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.sparse_pairing
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.removed_pairings
feit_assert_no_direct_conclusion_hypothesis Feit.D4BalancedOriginalFiniteR53.coefficients_fixed

#print Feit.D4BalancedOriginalFiniteR53.Label
#print Feit.D4BalancedOriginalFiniteR53.Vector
#print Feit.D4BalancedOriginalFiniteR53.alpha
#print Feit.D4BalancedOriginalFiniteR53.size
#print Feit.D4BalancedOriginalFiniteR53.cycleMap
#print Feit.D4BalancedOriginalFiniteR53.kleinMap
#print Feit.D4BalancedOriginalFiniteR53.fixedCount
#print Feit.D4BalancedOriginalFiniteR53.stabilizerCount
#print Feit.D4BalancedOriginalFiniteR53.exceptionalIndex
#print Feit.D4BalancedOriginalFiniteR53.weight
#print Feit.D4BalancedOriginalFiniteR53.mu
#print Feit.D4BalancedOriginalFiniteR53.removed
#print Feit.D4BalancedOriginalFiniteR53.cycle_maps_bijective
#print Feit.D4BalancedOriginalFiniteR53.klein_maps_distinct
#print Feit.D4BalancedOriginalFiniteR53.klein_maps_bijective
#print Feit.D4BalancedOriginalFiniteR53.fixed_label_counts
#print Feit.D4BalancedOriginalFiniteR53.klein_stabilizer_count
#print Feit.D4BalancedOriginalFiniteR53.exceptional_index
#print Feit.D4BalancedOriginalFiniteR53.sparse_frame
#print Feit.D4BalancedOriginalFiniteR53.sparse_root_lattice
#print Feit.D4BalancedOriginalFiniteR53.sparse_nonzero
#print Feit.D4BalancedOriginalFiniteR53.sparse_norm
#print Feit.D4BalancedOriginalFiniteR53.sparse_pairing
#print Feit.D4BalancedOriginalFiniteR53.removed_pairings
#print Feit.D4BalancedOriginalFiniteR53.coefficients_fixed

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.D4BalancedOriginalFiniteR53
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
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing complete-inventory value {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Complete-inventory expression contains a placeholder: {declaration}"

