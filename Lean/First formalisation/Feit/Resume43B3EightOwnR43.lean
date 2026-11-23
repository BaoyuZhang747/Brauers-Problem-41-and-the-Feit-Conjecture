import Feit.AxiomGate
import Feit.B3UnitaryEightOriginalR43
import Feit.B3UnitaryEightMinusPlaneR43

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! New CF8 original constructor and literal minus-plane alignment only.
No historical replay or whole B3 conclusion is asserted. -/

run_cmd do
  for declaration in #[`Feit.B3UnitaryEightOriginalR43.Index, `Feit.B3UnitaryEightOriginalR43.correctedRegular, `Feit.B3UnitaryEightOriginalR43.correctedRegular_injective, `Feit.B3UnitaryEightOriginalR43.corrected_spinor_one, `Feit.B3UnitaryEightOriginalR43.omegaTorus, `Feit.B3UnitaryEightOriginalR43.omegaTorus_injective, `Feit.B3UnitaryEightOriginalR43.ambientTorus, `Feit.B3UnitaryEightOriginalR43.ambientTorus_injective, `Feit.B3UnitaryEightOriginalR43.ambientTorus_mem, `Feit.B3UnitaryEightOriginalR43.ambientTorus_commute, `Feit.B3UnitaryEightOriginalR43.exists_original_eight_pair, `Feit.B3UnitaryEightMinusPlaneR43.fourth_power, `Feit.B3UnitaryEightMinusPlaneR43.norm_minus_one, `Feit.B3UnitaryEightMinusPlaneR43.corrected_third_entry] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3UnitaryEightOriginalR43
feit_assert_module_axioms Feit.B3UnitaryEightMinusPlaneR43

feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.Index
feit_report_type Feit.B3UnitaryEightOriginalR43.Index
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.correctedRegular
feit_report_type Feit.B3UnitaryEightOriginalR43.correctedRegular
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.correctedRegular_injective
feit_report_type Feit.B3UnitaryEightOriginalR43.correctedRegular_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.corrected_spinor_one
feit_report_type Feit.B3UnitaryEightOriginalR43.corrected_spinor_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.omegaTorus
feit_report_type Feit.B3UnitaryEightOriginalR43.omegaTorus
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.omegaTorus_injective
feit_report_type Feit.B3UnitaryEightOriginalR43.omegaTorus_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.ambientTorus
feit_report_type Feit.B3UnitaryEightOriginalR43.ambientTorus
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.ambientTorus_injective
feit_report_type Feit.B3UnitaryEightOriginalR43.ambientTorus_injective
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.ambientTorus_mem
feit_report_type Feit.B3UnitaryEightOriginalR43.ambientTorus_mem
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.ambientTorus_commute
feit_report_type Feit.B3UnitaryEightOriginalR43.ambientTorus_commute
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightOriginalR43.exists_original_eight_pair
feit_report_type Feit.B3UnitaryEightOriginalR43.exists_original_eight_pair
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightMinusPlaneR43.fourth_power
feit_report_type Feit.B3UnitaryEightMinusPlaneR43.fourth_power
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightMinusPlaneR43.norm_minus_one
feit_report_type Feit.B3UnitaryEightMinusPlaneR43.norm_minus_one
feit_assert_no_direct_conclusion_hypothesis Feit.B3UnitaryEightMinusPlaneR43.corrected_third_entry
feit_report_type Feit.B3UnitaryEightMinusPlaneR43.corrected_third_entry

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3UnitaryEightOriginalR43, `Feit.B3UnitaryEightMinusPlaneR43] do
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
