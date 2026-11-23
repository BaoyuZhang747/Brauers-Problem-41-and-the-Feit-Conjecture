import Feit.AxiomGate
import Feit.E6OriginalBorelSupplementR44
import Feit.E6OriginalBorelAmbientR44
import Feit.E6RationalBorelMatchedR44
import Feit.E6RationalOriginalTwentyR44

open Lean Meta Elab Command
noncomputable section
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
/-! New-only four-module E6 Borel/rational application controls.
Printed type abbreviations remain qualified; serialized-expression checks
inspect complete types and values. Source applicability is reviewed separately.
-/
run_cmd do
  for declaration in #[`Feit.E6OriginalBorelSupplementR44.fixed_factor, `Feit.E6OriginalBorelSupplementR44.original_cover, `Feit.E6OriginalBorelAmbientR44.mem_lower, `Feit.E6OriginalBorelAmbientR44.cover, `Feit.E6OriginalBorelAmbientR44.proper, `Feit.E6OriginalBorelAmbientR44.original_actor_stability, `Feit.E6RationalBorelMatchedR44.same_upper_matched, `Feit.E6RationalOriginalTwentyR44.original_rational_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6OriginalBorelSupplementR44
feit_assert_module_axioms Feit.E6OriginalBorelAmbientR44
feit_assert_module_axioms Feit.E6RationalBorelMatchedR44
feit_assert_module_axioms Feit.E6RationalOriginalTwentyR44

feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalBorelSupplementR44.fixed_factor
feit_report_type Feit.E6OriginalBorelSupplementR44.fixed_factor
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalBorelSupplementR44.original_cover
feit_report_type Feit.E6OriginalBorelSupplementR44.original_cover
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalBorelAmbientR44.mem_lower
feit_report_type Feit.E6OriginalBorelAmbientR44.mem_lower
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalBorelAmbientR44.cover
feit_report_type Feit.E6OriginalBorelAmbientR44.cover
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalBorelAmbientR44.proper
feit_report_type Feit.E6OriginalBorelAmbientR44.proper
feit_assert_no_direct_conclusion_hypothesis Feit.E6OriginalBorelAmbientR44.original_actor_stability
feit_report_type Feit.E6OriginalBorelAmbientR44.original_actor_stability
feit_assert_no_direct_conclusion_hypothesis Feit.E6RationalBorelMatchedR44.same_upper_matched
feit_report_type Feit.E6RationalBorelMatchedR44.same_upper_matched
feit_assert_no_direct_conclusion_hypothesis Feit.E6RationalOriginalTwentyR44.original_rational_matched
feit_report_type Feit.E6RationalOriginalTwentyR44.original_rational_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6OriginalBorelSupplementR44, `Feit.E6OriginalBorelAmbientR44, `Feit.E6RationalBorelMatchedR44, `Feit.E6RationalOriginalTwentyR44] do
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
