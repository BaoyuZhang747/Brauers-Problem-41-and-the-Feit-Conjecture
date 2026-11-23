import Feit.AxiomGate
import Feit.B3OriginalPairedDualityR44
import Feit.B3FaithfulOriginalActorR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Only four declarations in the two new actual B8 actor modules. Printed types may abbreviate deep terms; structural checks inspect serialized expressions. -/

run_cmd do
  for declaration in #[`Feit.B3OriginalPairedDualityR44.commute_from_quotient, `Feit.B3OriginalPairedDualityR44.inner_diagonal_from_quotient, `Feit.B3OriginalPairedDualityR44.exists_original_duality, `Feit.B3FaithfulOriginalActorR44.original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3OriginalPairedDualityR44
feit_assert_module_axioms Feit.B3FaithfulOriginalActorR44

feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPairedDualityR44.commute_from_quotient
feit_report_type Feit.B3OriginalPairedDualityR44.commute_from_quotient
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPairedDualityR44.inner_diagonal_from_quotient
feit_report_type Feit.B3OriginalPairedDualityR44.inner_diagonal_from_quotient
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPairedDualityR44.exists_original_duality
feit_report_type Feit.B3OriginalPairedDualityR44.exists_original_duality
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulOriginalActorR44.original_realization
feit_report_type Feit.B3FaithfulOriginalActorR44.original_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3OriginalPairedDualityR44, `Feit.B3FaithfulOriginalActorR44] do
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
