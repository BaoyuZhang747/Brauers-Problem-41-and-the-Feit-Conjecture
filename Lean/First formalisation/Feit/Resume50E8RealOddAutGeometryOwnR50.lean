import Feit.AxiomGate
import Feit.E8RealOddOriginalAutGeometryR50

/-! First focused audit of the literal Aut(S) original geometry and prescribed outer quotient. No full finite-order assertion on the field automorphism is used. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
run_cmd do
  for declaration in #[`Feit.E8RealOddOriginalAutGeometryR50.original_conjugation_covariance,
    `Feit.E8RealOddOriginalAutGeometryR50.original_lower_normalized,
    `Feit.E8RealOddOriginalAutGeometryR50.original_inner_lower_proper,
    `Feit.E8RealOddOriginalAutGeometryR50.original_inner_intersection,
    `Feit.E8RealOddOriginalAutGeometryR50.original_aut_geometry,
    `Feit.E8RealOddOriginalAutGeometryR50.original_given_outer_geometry,
    `Feit.E8RealOddOriginalAutGeometryR50.original_given_outer_quotient] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalAutGeometryR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalAutGeometryR50.original_conjugation_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalAutGeometryR50.original_lower_normalized
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalAutGeometryR50.original_inner_lower_proper
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalAutGeometryR50.original_inner_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalAutGeometryR50.original_aut_geometry
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalAutGeometryR50.original_given_outer_geometry
feit_report_type Feit.E8RealOddOriginalAutGeometryR50.original_conjugation_covariance
feit_report_type Feit.E8RealOddOriginalAutGeometryR50.original_lower_normalized
feit_report_type Feit.E8RealOddOriginalAutGeometryR50.original_inner_lower_proper
feit_report_type Feit.E8RealOddOriginalAutGeometryR50.original_inner_intersection
feit_report_type Feit.E8RealOddOriginalAutGeometryR50.original_aut_geometry
feit_report_type Feit.E8RealOddOriginalAutGeometryR50.original_given_outer_geometry
feit_report_type Feit.E8RealOddOriginalAutGeometryR50.original_given_outer_quotient

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8RealOddOriginalAutGeometryR50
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
