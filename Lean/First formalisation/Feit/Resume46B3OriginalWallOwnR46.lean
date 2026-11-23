import Feit.AxiomGate
import Feit.B3UnitaryFromWallR46

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Six new R46 modules only: sixteen proposition controls, five qualified
type reports, module gates and inventories. Source packaging is checked
for hidden placeholders but earns no additional mathematical credit.
No old audit replay; source applicability remains qualified and printed
deep terms may be elided. -/

run_cmd do
  for declaration in #[`Feit.B3ResidualPlaneRestrictionR46.plane_projection_injective, `Feit.B3ResidualPlaneRestrictionR46.actual_centralizer_card, `Feit.B3WallPrimaryRestrictionR46.centralizerMap_injective, `Feit.B3WallPrimaryRestrictionR46.joint_injective, `Feit.B3WallPrimaryRestrictionR46.right_commutes, `Feit.B3WallPrimaryRestrictionR46.residual_eighth, `Feit.B3ResidualOriginalSpectrumR46.PlaneRestriction.card_divides, `Feit.B3ResidualOriginalSpectrumR46.residual_exponents_zero, `Feit.B3ResidualOriginalSpectrumR46.residual_identity, `Feit.B3ResidualOriginalSpectrumR46.original_spectrum, `Feit.B3EighthOriginalWallPacketR46.OriginalSevenSpace.residual_cases, `Feit.B3EighthOriginalWallPacketR46.original_eigenvalue_order, `Feit.B3EighthOriginalWallPacketR46.regular_block_determinant, `Feit.B3EighthOriginalWallPacketR46.from_original_coordinates, `Feit.B3EighthWallInputR46.Input.packet, `Feit.B3UnitaryFromWallR46.original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3ResidualPlaneRestrictionR46
feit_assert_module_axioms Feit.B3WallPrimaryRestrictionR46
feit_assert_module_axioms Feit.B3ResidualOriginalSpectrumR46
feit_assert_module_axioms Feit.B3EighthOriginalWallPacketR46
feit_assert_module_axioms Feit.B3EighthWallInputR46
feit_assert_module_axioms Feit.B3UnitaryFromWallR46

feit_assert_no_direct_conclusion_hypothesis Feit.B3ResidualPlaneRestrictionR46.plane_projection_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3ResidualPlaneRestrictionR46.actual_centralizer_card
feit_assert_no_direct_conclusion_hypothesis Feit.B3WallPrimaryRestrictionR46.centralizerMap_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3WallPrimaryRestrictionR46.joint_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3WallPrimaryRestrictionR46.right_commutes
feit_assert_no_direct_conclusion_hypothesis Feit.B3WallPrimaryRestrictionR46.residual_eighth
feit_assert_no_direct_conclusion_hypothesis Feit.B3ResidualOriginalSpectrumR46.PlaneRestriction.card_divides
feit_assert_no_direct_conclusion_hypothesis Feit.B3ResidualOriginalSpectrumR46.residual_exponents_zero
feit_assert_no_direct_conclusion_hypothesis Feit.B3ResidualOriginalSpectrumR46.residual_identity
feit_assert_no_direct_conclusion_hypothesis Feit.B3ResidualOriginalSpectrumR46.original_spectrum
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthOriginalWallPacketR46.OriginalSevenSpace.residual_cases
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthOriginalWallPacketR46.original_eigenvalue_order
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthOriginalWallPacketR46.regular_block_determinant
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthOriginalWallPacketR46.from_original_coordinates
feit_assert_no_direct_conclusion_hypothesis Feit.B3EighthWallInputR46.Input.packet
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryFromWallR46.original_realization

feit_report_type Feit.B3WallPrimaryRestrictionR46.residual_eighth
feit_report_type Feit.B3ResidualOriginalSpectrumR46.original_spectrum
feit_report_type Feit.B3EighthOriginalWallPacketR46.from_original_coordinates
feit_report_type Feit.B3EighthWallInputR46.Input.packet
feit_report_type Feit.B3UnitaryFromWallR46.original_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3ResidualPlaneRestrictionR46, `Feit.B3WallPrimaryRestrictionR46, `Feit.B3ResidualOriginalSpectrumR46, `Feit.B3EighthOriginalWallPacketR46, `Feit.B3EighthWallInputR46, `Feit.B3UnitaryFromWallR46] do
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
