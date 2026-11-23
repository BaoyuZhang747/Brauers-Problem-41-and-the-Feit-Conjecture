import Feit.AxiomGate
import Feit.E8InvertedOppositeFullActorReuseR50
import Feit.E8InvertedOriginalOppositePairR50
import Feit.E8InvertedOriginalParameterOppositeR50

/-! New-only opposite HC assembly audit: the exact checked generic finishing
alias and the new original source caller plus same-parameter wrapper. Three serialized
values, three module gates/inventories, three limited direct-premise controls
and three qualified20k reports. No retained R31/R29/source-fixity proof audit is replayed. Original E8
support, normalized Hecke dictionaries and census applicability stay separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E8InvertedOppositeFullActorReuseR50.matched_of_extension,
      `Feit.E8InvertedOriginalOppositePairR50.exists_original_opposite_pair,
      `Feit.E8InvertedOriginalParameterOppositeR50.exists_original_parameter_opposite_pair] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8InvertedOppositeFullActorReuseR50
feit_assert_module_axioms Feit.E8InvertedOriginalOppositePairR50
feit_assert_module_axioms Feit.E8InvertedOriginalParameterOppositeR50
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOppositeFullActorReuseR50.matched_of_extension
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalOppositePairR50.exists_original_opposite_pair
feit_assert_no_direct_conclusion_hypothesis Feit.E8InvertedOriginalParameterOppositeR50.exists_original_parameter_opposite_pair
feit_report_type Feit.E8InvertedOppositeFullActorReuseR50.matched_of_extension
feit_report_type Feit.E8InvertedOriginalOppositePairR50.exists_original_opposite_pair
feit_report_type Feit.E8InvertedOriginalParameterOppositeR50.exists_original_parameter_opposite_pair

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8InvertedOppositeFullActorReuseR50,
      `Feit.E8InvertedOriginalOppositePairR50,
      `Feit.E8InvertedOriginalParameterOppositeR50] do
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
