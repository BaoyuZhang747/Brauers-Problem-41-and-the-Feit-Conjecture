import Feit.AxiomGate
import Feit.EvenDOriginalSymmetrySubspaceR50

/-! First new-only audit of the same-vector plane restriction link.
Seven serialized values, six limited premise controls, five bounded type
reports and one complete module gate/inventory. The original plane, rational
quadratic model and product-torus attachment remain explicit source scope.
No prior symmetry, graph or torus inversion audit is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.EvenDOriginalSymmetrySubspaceR50.original_subspace_stable,
    `Feit.EvenDOriginalSymmetrySubspaceR50.restrictedSymmetry,
    `Feit.EvenDOriginalSymmetrySubspaceR50.original_restriction,
    `Feit.EvenDOriginalSymmetrySubspaceR50.original_complement_fixed,
    `Feit.EvenDOriginalSymmetrySubspaceR50.original_restricted_involutive,
    `Feit.EvenDOriginalSymmetrySubspaceR50.original_restricted_order_two,
    `Feit.EvenDOriginalSymmetrySubspaceR50.original_restricted_isometry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.EvenDOriginalSymmetrySubspaceR50
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSymmetrySubspaceR50.original_subspace_stable
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSymmetrySubspaceR50.original_restriction
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSymmetrySubspaceR50.original_complement_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSymmetrySubspaceR50.original_restricted_involutive
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSymmetrySubspaceR50.original_restricted_order_two
feit_assert_no_direct_conclusion_hypothesis Feit.EvenDOriginalSymmetrySubspaceR50.original_restricted_isometry
feit_report_type Feit.EvenDOriginalSymmetrySubspaceR50.restrictedSymmetry
feit_report_type Feit.EvenDOriginalSymmetrySubspaceR50.original_restriction
feit_report_type Feit.EvenDOriginalSymmetrySubspaceR50.original_complement_fixed
feit_report_type Feit.EvenDOriginalSymmetrySubspaceR50.original_restricted_order_two
feit_report_type Feit.EvenDOriginalSymmetrySubspaceR50.original_restricted_isometry

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.EvenDOriginalSymmetrySubspaceR50] do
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
