import Feit.AxiomGate
import Feit.E7MixedUpperGaloisR49

/-! First focused audit of the new same-projective-upper Galois comparison.
Earlier mixed scalar/cocycle/matrix and original covariance audits are reused.
The original character-return source and lower comparison remain explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E7MixedUpperGaloisR49.exists_twisted_coefficient_matrix,
      `Feit.E7MixedUpperGaloisR49.fieldLine,
      `Feit.E7MixedUpperGaloisR49.fieldLine_value,
      `Feit.E7MixedUpperGaloisR49.return_scalar_period,
      `Feit.E7MixedUpperGaloisR49.exists_same_projective_return] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7MixedUpperGaloisR49
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedUpperGaloisR49.exists_twisted_coefficient_matrix
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedUpperGaloisR49.return_scalar_period
feit_assert_no_direct_conclusion_hypothesis Feit.E7MixedUpperGaloisR49.exists_same_projective_return
feit_report_type Feit.E7MixedUpperGaloisR49.exists_twisted_coefficient_matrix
feit_report_type Feit.E7MixedUpperGaloisR49.fieldLine
feit_report_type Feit.E7MixedUpperGaloisR49.fieldLine_value
feit_report_type Feit.E7MixedUpperGaloisR49.return_scalar_period
feit_report_type Feit.E7MixedUpperGaloisR49.exists_same_projective_return
#print Feit.E7MixedUpperGaloisR49.return_scalar_period
#print Feit.E7MixedUpperGaloisR49.exists_same_projective_return

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E7MixedUpperGaloisR49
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
