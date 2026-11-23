import Feit.AxiomGate
import Feit.E8CubicOriginalLatticeObstructionR51

/-! First new-only audit of the exact original integral lattice obstruction. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8CubicOriginalLatticeObstructionR51.original_cyclotomic_fourteen,
      `Feit.E8CubicOriginalLatticeObstructionR51.original_integral_bezout,
      `Feit.E8CubicOriginalLatticeObstructionR51.original_projection_polynomial,
      `Feit.E8CubicOriginalLatticeObstructionR51.original_integral_projection,
      `Feit.E8CubicOriginalLatticeObstructionR51.original_integral_decomposition,
      `Feit.E8CubicOriginalLatticeObstructionR51.original_projection_on_kernel,
      `Feit.E8CubicOriginalLatticeObstructionR51.original_even_rank_two_determinant_ne_one,
      `Feit.E8CubicOriginalLatticeObstructionR51.original_even_gram_det_ne_one] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8CubicOriginalLatticeObstructionR51

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8CubicOriginalLatticeObstructionR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName}: {declaration} kind={kind}"

feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalLatticeObstructionR51.original_cyclotomic_fourteen
feit_report_type Feit.E8CubicOriginalLatticeObstructionR51.original_cyclotomic_fourteen
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalLatticeObstructionR51.original_integral_bezout
feit_report_type Feit.E8CubicOriginalLatticeObstructionR51.original_integral_bezout
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalLatticeObstructionR51.original_projection_polynomial
feit_report_type Feit.E8CubicOriginalLatticeObstructionR51.original_projection_polynomial
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalLatticeObstructionR51.original_integral_projection
feit_report_type Feit.E8CubicOriginalLatticeObstructionR51.original_integral_projection
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalLatticeObstructionR51.original_integral_decomposition
feit_report_type Feit.E8CubicOriginalLatticeObstructionR51.original_integral_decomposition
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalLatticeObstructionR51.original_projection_on_kernel
feit_report_type Feit.E8CubicOriginalLatticeObstructionR51.original_projection_on_kernel
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalLatticeObstructionR51.original_even_rank_two_determinant_ne_one
feit_report_type Feit.E8CubicOriginalLatticeObstructionR51.original_even_rank_two_determinant_ne_one
feit_assert_no_direct_conclusion_hypothesis Feit.E8CubicOriginalLatticeObstructionR51.original_even_gram_det_ne_one
feit_report_type Feit.E8CubicOriginalLatticeObstructionR51.original_even_gram_det_ne_one
set_option pp.proofs true in
#print Feit.E8CubicOriginalLatticeObstructionR51.original_integral_projection
