import Feit.AxiomGate
import Feit.B3CentralTwistPairR44
import Feit.B3CentralScalarPowersR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Only six declarations in the new R44 central-twist and scalar-power modules. -/

run_cmd do
  for declaration in #[`Feit.B3CentralTwistPairR44.rational_pair_sum, `Feit.B3CentralTwistPairR44.finrank_le_two, `Feit.B3CentralScalarPowersR44.even_scalar_fixed, `Feit.B3CentralScalarPowersR44.conjugate_lift_odd_power, `Feit.B3CentralScalarPowersR44.central_square_power, `Feit.B3CentralScalarPowersR44.order_four_power] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3CentralTwistPairR44
feit_assert_module_axioms Feit.B3CentralScalarPowersR44

feit_assert_no_direct_conclusion_hypothesis Feit.B3CentralTwistPairR44.rational_pair_sum
feit_report_type Feit.B3CentralTwistPairR44.rational_pair_sum
feit_assert_no_direct_conclusion_hypothesis Feit.B3CentralTwistPairR44.finrank_le_two
feit_report_type Feit.B3CentralTwistPairR44.finrank_le_two
feit_assert_no_direct_conclusion_hypothesis Feit.B3CentralScalarPowersR44.even_scalar_fixed
feit_report_type Feit.B3CentralScalarPowersR44.even_scalar_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3CentralScalarPowersR44.conjugate_lift_odd_power
feit_report_type Feit.B3CentralScalarPowersR44.conjugate_lift_odd_power
feit_assert_no_direct_conclusion_hypothesis Feit.B3CentralScalarPowersR44.central_square_power
feit_report_type Feit.B3CentralScalarPowersR44.central_square_power
feit_assert_no_direct_conclusion_hypothesis Feit.B3CentralScalarPowersR44.order_four_power
feit_report_type Feit.B3CentralScalarPowersR44.order_four_power

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3CentralTwistPairR44, `Feit.B3CentralScalarPowersR44] do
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
