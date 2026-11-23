import Feit.AxiomGate
import Feit.TrialityTorusOriginalInverterR44
import Feit.TrialityTorusOriginalLowerR44
import Feit.TrialityTorusOriginalPreimageR44
import Feit.TrialityTorusOriginalUpperR44
import Feit.TrialityTorusOriginalJoiningR44
import Feit.TrialityTorusOriginalConclusionR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false

/-! New original toral T5 chain only: six modules, fourteen selected
logical values, fourteen limited direct-premise controls and fourteen
qualified type displays. Deep types may elide. Module axioms and serialized
selected values are inspected; this does not prove original source
specialization or replace semantic reviews. The older Lang/odd-duality/
cyclic-joining engines and the three previous SMALL R44 audits are reused,
not replayed. TYPEA's one upper-source module is audited here exactly once.
The T1 structure, same-R applicability and earlier T2 pair stay explicit. -/
run_cmd do
  for declaration in #[`Feit.TrialityTorusOriginalInverterR44.exists_original_rational_torus_inverter, `Feit.TrialityTorusOriginalLowerR44.conjugation_on_torus, `Feit.TrialityTorusOriginalLowerR44.quotient_fixed, `Feit.TrialityTorusOriginalLowerR44.original_lower_odd_extension, `Feit.TrialityTorusOriginalPreimageR44.normalMap_bijective, `Feit.TrialityTorusOriginalPreimageR44.primaryMap_bijective, `Feit.TrialityTorusOriginalPreimageR44.transport_same_lower_extension, `Feit.TrialityTorusOriginalPreimageR44.original_canonical_lower_odd_extension, `Feit.TrialityTorusOriginalUpperR44.original_real, `Feit.TrialityTorusOriginalUpperR44.original_odd_upper, `Feit.TrialityTorusOriginalJoiningR44.original_lower_invariant, `Feit.TrialityTorusOriginalJoiningR44.original_odd_common_return, `Feit.TrialityTorusOriginalJoiningR44.original_toral_join_from_upper, `Feit.TrialityTorusOriginalConclusionR44.original_toral_conclusion] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityTorusOriginalInverterR44
feit_assert_module_axioms Feit.TrialityTorusOriginalLowerR44
feit_assert_module_axioms Feit.TrialityTorusOriginalPreimageR44
feit_assert_module_axioms Feit.TrialityTorusOriginalUpperR44
feit_assert_module_axioms Feit.TrialityTorusOriginalJoiningR44
feit_assert_module_axioms Feit.TrialityTorusOriginalConclusionR44

feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalInverterR44.exists_original_rational_torus_inverter
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalLowerR44.conjugation_on_torus
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalLowerR44.quotient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalLowerR44.original_lower_odd_extension
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalPreimageR44.normalMap_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalPreimageR44.primaryMap_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalPreimageR44.transport_same_lower_extension
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalPreimageR44.original_canonical_lower_odd_extension
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalUpperR44.original_real
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalUpperR44.original_odd_upper
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalJoiningR44.original_lower_invariant
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalJoiningR44.original_odd_common_return
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalJoiningR44.original_toral_join_from_upper
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityTorusOriginalConclusionR44.original_toral_conclusion

feit_report_type Feit.TrialityTorusOriginalInverterR44.exists_original_rational_torus_inverter
feit_report_type Feit.TrialityTorusOriginalLowerR44.conjugation_on_torus
feit_report_type Feit.TrialityTorusOriginalLowerR44.quotient_fixed
feit_report_type Feit.TrialityTorusOriginalLowerR44.original_lower_odd_extension
feit_report_type Feit.TrialityTorusOriginalPreimageR44.normalMap_bijective
feit_report_type Feit.TrialityTorusOriginalPreimageR44.primaryMap_bijective
feit_report_type Feit.TrialityTorusOriginalPreimageR44.transport_same_lower_extension
feit_report_type Feit.TrialityTorusOriginalPreimageR44.original_canonical_lower_odd_extension
feit_report_type Feit.TrialityTorusOriginalUpperR44.original_real
feit_report_type Feit.TrialityTorusOriginalUpperR44.original_odd_upper
feit_report_type Feit.TrialityTorusOriginalJoiningR44.original_lower_invariant
feit_report_type Feit.TrialityTorusOriginalJoiningR44.original_odd_common_return
feit_report_type Feit.TrialityTorusOriginalJoiningR44.original_toral_join_from_upper
feit_report_type Feit.TrialityTorusOriginalConclusionR44.original_toral_conclusion

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityTorusOriginalInverterR44, `Feit.TrialityTorusOriginalLowerR44, `Feit.TrialityTorusOriginalPreimageR44, `Feit.TrialityTorusOriginalUpperR44, `Feit.TrialityTorusOriginalJoiningR44, `Feit.TrialityTorusOriginalConclusionR44] do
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
