import Feit.AxiomGate
import Feit.TrialityIsolatedOriginalSeriesBindingR44
import Feit.TrialityPrincipalOriginalSourceR44
import Feit.TrialityPositiveOriginalRawR44
import Feit.TrialityNegativeOriginalRawR44
import Feit.TrialityUnipotentOriginalAllR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false

/-! New R44 triality original attachments only: five modules, twelve
selected logical values and twelve limited direct-premise controls.
Fourteen reported types include the two raw common source records.
Deep types may elide. These checks do not prove source dictionary
inhabitation or replace the independent source reviews. The retained
R33 engines, earlier SMALL audits and their proofs are not replayed.
The two raw adapters have zero separate underlying-theory credit. -/
run_cmd do
  for declaration in #[`Feit.TrialityIsolatedOriginalSeriesBindingR44.original_occurrence, `Feit.TrialityIsolatedOriginalSeriesBindingR44.original_isolated_rational_extension_and_relation, `Feit.TrialityPrincipalOriginalSourceR44.principalMultiplicity_ne_zero, `Feit.TrialityPrincipalOriginalSourceR44.original_principal_from_actual_labels, `Feit.TrialityPrincipalOriginalSourceR44.original_odd_principal_source, `Feit.TrialityPrincipalOriginalSourceR44.original_even_principal_source, `Feit.TrialityPositiveOriginalRawR44.positive_odd_raw, `Feit.TrialityPositiveOriginalRawR44.positive_even_raw, `Feit.TrialityNegativeOriginalRawR44.negative_odd_raw, `Feit.TrialityNegativeOriginalRawR44.negative_even_raw, `Feit.TrialityUnipotentOriginalAllR44.original_odd_all_eight, `Feit.TrialityUnipotentOriginalAllR44.original_even_all_eight] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"


feit_assert_module_axioms Feit.TrialityIsolatedOriginalSeriesBindingR44
feit_assert_module_axioms Feit.TrialityPrincipalOriginalSourceR44
feit_assert_module_axioms Feit.TrialityPositiveOriginalRawR44
feit_assert_module_axioms Feit.TrialityNegativeOriginalRawR44
feit_assert_module_axioms Feit.TrialityUnipotentOriginalAllR44

feit_assert_no_direct_conclusion_hypothesis Feit.TrialityIsolatedOriginalSeriesBindingR44.original_occurrence
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityIsolatedOriginalSeriesBindingR44.original_isolated_rational_extension_and_relation
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPrincipalOriginalSourceR44.principalMultiplicity_ne_zero
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPrincipalOriginalSourceR44.original_principal_from_actual_labels
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPrincipalOriginalSourceR44.original_odd_principal_source
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPrincipalOriginalSourceR44.original_even_principal_source
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPositiveOriginalRawR44.positive_odd_raw
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityPositiveOriginalRawR44.positive_even_raw
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNegativeOriginalRawR44.negative_odd_raw
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityNegativeOriginalRawR44.negative_even_raw
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOriginalAllR44.original_odd_all_eight
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityUnipotentOriginalAllR44.original_even_all_eight

feit_report_type Feit.TrialityIsolatedOriginalSeriesBindingR44.original_occurrence
feit_report_type Feit.TrialityIsolatedOriginalSeriesBindingR44.original_isolated_rational_extension_and_relation
feit_report_type Feit.TrialityPrincipalOriginalSourceR44.principalMultiplicity_ne_zero
feit_report_type Feit.TrialityPrincipalOriginalSourceR44.original_principal_from_actual_labels
feit_report_type Feit.TrialityPrincipalOriginalSourceR44.original_odd_principal_source
feit_report_type Feit.TrialityPrincipalOriginalSourceR44.original_even_principal_source
feit_report_type Feit.TrialityPositiveOriginalRawR44.positive_odd_raw
feit_report_type Feit.TrialityPositiveOriginalRawR44.positive_even_raw
feit_report_type Feit.TrialityNegativeOriginalRawR44.negative_odd_raw
feit_report_type Feit.TrialityNegativeOriginalRawR44.negative_even_raw
feit_report_type Feit.TrialityUnipotentOriginalAllR44.original_odd_all_eight
feit_report_type Feit.TrialityUnipotentOriginalAllR44.original_even_all_eight
feit_report_type Feit.TrialityPositiveOriginalRawR44.PositiveRaw
feit_report_type Feit.TrialityNegativeOriginalRawR44.NegativeRaw

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityIsolatedOriginalSeriesBindingR44, `Feit.TrialityPrincipalOriginalSourceR44, `Feit.TrialityPositiveOriginalRawR44, `Feit.TrialityNegativeOriginalRawR44, `Feit.TrialityUnipotentOriginalAllR44] do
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
