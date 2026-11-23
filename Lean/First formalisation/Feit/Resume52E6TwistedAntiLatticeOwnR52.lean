import Feit.AxiomGate
import Feit.E6TwistedAntiOriginalLatticeR52

/-! First new-only exact stored-declaration audit. Parent math must pass
before this audit is admitted. No ancestor is re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.E6TwistedAntiOriginalLatticeR52.generators,
      `Feit.E6TwistedAntiOriginalLatticeR52.latticeMap,
      `Feit.E6TwistedAntiOriginalLatticeR52.lattice,
      `Feit.E6TwistedAntiOriginalLatticeR52.latticeMap_coordinates,
      `Feit.E6TwistedAntiOriginalLatticeR52.mem_lattice,
      `Feit.E6TwistedAntiOriginalLatticeR52.residue,
      `Feit.E6TwistedAntiOriginalLatticeR52.lattice_eq_kernel,
      `Feit.E6TwistedAntiOriginalLatticeR52.residue_surjective,
      `Feit.E6TwistedAntiOriginalLatticeR52.quotientEquiv,
      `Feit.E6TwistedAntiOriginalLatticeR52.quotientEquiv_mk,
      `Feit.E6TwistedAntiOriginalLatticeR52.quotient_card,
      `Feit.E6TwistedAntiOriginalLatticeR52.original_simple_residues,
      `Feit.E6TwistedAntiOriginalLatticeR52.original_gamma_residue,
      `Feit.E6TwistedAntiOriginalLatticeR52.original_gamma_lattice,
      `Feit.E6TwistedAntiOriginalLatticeR52.quotient_gamma_coordinates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedAntiOriginalLatticeR52
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.generators
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.latticeMap
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.lattice
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalLatticeR52.latticeMap_coordinates
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.latticeMap_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalLatticeR52.mem_lattice
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.mem_lattice
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.residue
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalLatticeR52.lattice_eq_kernel
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.lattice_eq_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalLatticeR52.residue_surjective
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.residue_surjective
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.quotientEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalLatticeR52.quotientEquiv_mk
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.quotientEquiv_mk
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalLatticeR52.quotient_card
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.quotient_card
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalLatticeR52.original_simple_residues
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.original_simple_residues
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalLatticeR52.original_gamma_residue
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.original_gamma_residue
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalLatticeR52.original_gamma_lattice
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.original_gamma_lattice
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedAntiOriginalLatticeR52.quotient_gamma_coordinates
feit_report_type Feit.E6TwistedAntiOriginalLatticeR52.quotient_gamma_coordinates

#print Feit.E6TwistedAntiOriginalLatticeR52.generators
#print Feit.E6TwistedAntiOriginalLatticeR52.latticeMap
#print Feit.E6TwistedAntiOriginalLatticeR52.lattice
#print Feit.E6TwistedAntiOriginalLatticeR52.latticeMap_coordinates
#print Feit.E6TwistedAntiOriginalLatticeR52.mem_lattice
#print Feit.E6TwistedAntiOriginalLatticeR52.residue
#print Feit.E6TwistedAntiOriginalLatticeR52.lattice_eq_kernel
#print Feit.E6TwistedAntiOriginalLatticeR52.residue_surjective
#print Feit.E6TwistedAntiOriginalLatticeR52.quotientEquiv
#print Feit.E6TwistedAntiOriginalLatticeR52.quotientEquiv_mk
#print Feit.E6TwistedAntiOriginalLatticeR52.quotient_card
#print Feit.E6TwistedAntiOriginalLatticeR52.original_simple_residues
#print Feit.E6TwistedAntiOriginalLatticeR52.original_gamma_residue
#print Feit.E6TwistedAntiOriginalLatticeR52.original_gamma_lattice
#print Feit.E6TwistedAntiOriginalLatticeR52.quotient_gamma_coordinates

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E6TwistedAntiOriginalLatticeR52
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
