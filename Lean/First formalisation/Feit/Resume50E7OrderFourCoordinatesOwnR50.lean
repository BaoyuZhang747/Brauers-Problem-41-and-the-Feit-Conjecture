import Feit.AxiomGate
import Feit.E7OrderFourOriginalRootMatricesR50
import Feit.E7OrderFourOriginalUniformCoordinatesR50

/-! First new-only audit of literal node-four root matrices and ordinary
Weyl projection coordinates. Thirty stored values (fourteen structural
definitions/abbreviations), sixteen limited direct controls, thirty bounded
type reports and two complete module gates/inventories. Both exact math
parents must pass first. Actual pinned root maps, rational torus correction,
preferred raw DL pairing and the SAME three Jordan maps remain separately
reviewed applications. No preceding order-four audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.E7OrderFourOriginalRootMatricesR50.Vec,
    `Feit.E7OrderFourOriginalRootMatricesR50.Mat,
    `Feit.E7OrderFourOriginalRootMatricesR50.cartan,
    `Feit.E7OrderFourOriginalRootMatricesR50.u,
    `Feit.E7OrderFourOriginalRootMatricesR50.v,
    `Feit.E7OrderFourOriginalRootMatricesR50.root,
    `Feit.E7OrderFourOriginalRootMatricesR50.factorA,
    `Feit.E7OrderFourOriginalRootMatricesR50.factorB,
    `Feit.E7OrderFourOriginalRootMatricesR50.reverse,
    `Feit.E7OrderFourOriginalRootMatricesR50.vPermutation,
    `Feit.E7OrderFourOriginalRootMatricesR50.omega4,
    `Feit.E7OrderFourOriginalRootMatricesR50.twiceOmega7,
    `Feit.E7OrderFourOriginalRootMatricesR50.original_v_extended_roots,
    `Feit.E7OrderFourOriginalRootMatricesR50.original_v_exchanges_factors,
    `Feit.E7OrderFourOriginalRootMatricesR50.original_u_opposes_factors,
    `Feit.E7OrderFourOriginalRootMatricesR50.original_u_involution,
    `Feit.E7OrderFourOriginalRootMatricesR50.original_v_involution,
    `Feit.E7OrderFourOriginalRootMatricesR50.original_commute,
    `Feit.E7OrderFourOriginalRootMatricesR50.original_u_isometry,
    `Feit.E7OrderFourOriginalRootMatricesR50.original_v_isometry,
    `Feit.E7OrderFourOriginalRootMatricesR50.original_u_parameter,
    `Feit.E7OrderFourOriginalRootMatricesR50.original_v_parameter,
    `Feit.E7OrderFourOriginalUniformCoordinatesR50.normalizedDL,
    `Feit.E7OrderFourOriginalUniformCoordinatesR50.normalizedProjection,
    `Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_projection_formula,
    `Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_projection_class,
    `Feit.E7OrderFourOriginalUniformCoordinatesR50.normalization_reindex,
    `Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_projection_covariance,
    `Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_DL_covariance,
    `Feit.E7OrderFourOriginalUniformCoordinatesR50.original_projection_from_raw_pairing] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7OrderFourOriginalRootMatricesR50
feit_assert_module_axioms Feit.E7OrderFourOriginalUniformCoordinatesR50
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalRootMatricesR50.original_v_extended_roots
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalRootMatricesR50.original_v_exchanges_factors
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalRootMatricesR50.original_u_opposes_factors
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalRootMatricesR50.original_u_involution
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalRootMatricesR50.original_v_involution
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalRootMatricesR50.original_commute
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalRootMatricesR50.original_u_isometry
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalRootMatricesR50.original_v_isometry
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalRootMatricesR50.original_u_parameter
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalRootMatricesR50.original_v_parameter
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_projection_formula
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_projection_class
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalUniformCoordinatesR50.normalization_reindex
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_projection_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_DL_covariance
feit_assert_no_direct_conclusion_hypothesis Feit.E7OrderFourOriginalUniformCoordinatesR50.original_projection_from_raw_pairing
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.Vec
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.Mat
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.cartan
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.u
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.v
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.root
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.factorA
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.factorB
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.reverse
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.vPermutation
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.omega4
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.twiceOmega7
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.original_v_extended_roots
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.original_v_exchanges_factors
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.original_u_opposes_factors
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.original_u_involution
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.original_v_involution
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.original_commute
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.original_u_isometry
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.original_v_isometry
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.original_u_parameter
feit_report_type Feit.E7OrderFourOriginalRootMatricesR50.original_v_parameter
feit_report_type Feit.E7OrderFourOriginalUniformCoordinatesR50.normalizedDL
feit_report_type Feit.E7OrderFourOriginalUniformCoordinatesR50.normalizedProjection
feit_report_type Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_projection_formula
feit_report_type Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_projection_class
feit_report_type Feit.E7OrderFourOriginalUniformCoordinatesR50.normalization_reindex
feit_report_type Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_projection_covariance
feit_report_type Feit.E7OrderFourOriginalUniformCoordinatesR50.normalized_DL_covariance
feit_report_type Feit.E7OrderFourOriginalUniformCoordinatesR50.original_projection_from_raw_pairing

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7OrderFourOriginalRootMatricesR50,
      `Feit.E7OrderFourOriginalUniformCoordinatesR50] do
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
