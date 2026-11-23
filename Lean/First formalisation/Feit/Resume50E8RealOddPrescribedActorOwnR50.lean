import Feit.AxiomGate
import Feit.E8RealOddOriginalPrescribedActorR50

/-! First focused audit of the six original actor and prescribed quotient exports. The order is the outer quotient order, with the same non-split power relation; no full automorphism order or complement is assumed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
run_cmd do
  for declaration in #[`Feit.E8RealOddOriginalPrescribedActorR50.original_intersection,
    `Feit.E8RealOddOriginalPrescribedActorR50.original_geometry,
    `Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_cover,
    `Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_lower_quotient,
    `Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_intersection,
    `Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_geometry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8RealOddOriginalPrescribedActorR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalPrescribedActorR50.original_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalPrescribedActorR50.original_geometry
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_cover
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_intersection
feit_assert_no_direct_conclusion_hypothesis Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_geometry
feit_report_type Feit.E8RealOddOriginalPrescribedActorR50.original_intersection
feit_report_type Feit.E8RealOddOriginalPrescribedActorR50.original_geometry
feit_report_type Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_cover
feit_report_type Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_lower_quotient
feit_report_type Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_intersection
feit_report_type Feit.E8RealOddOriginalPrescribedActorR50.original_prescribed_geometry

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.E8RealOddOriginalPrescribedActorR50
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
