import Feit.AxiomGate
import Feit.E8NonsplitOriginalCensusR51

/-! First new-only inspection of the nonsplit canonical realness/census
and independent HC exhaustion. All five definitions and ten theorems are
inspected. Native parent success and exact artifact admission gate use.
The direct-conclusion test applies to twelve selected declarations. It is
inapplicable to the three carrier-valued Nonreal definitions: it compares
their sort Type with a carrier binder, rather than a mathematical theorem.
Their stored values, full types, module axioms and inventory stay checked. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E8NonsplitOriginalCensusR51.IsReal,
      `Feit.E8NonsplitOriginalCensusR51.original_canonical_conjugation,
      `Feit.E8NonsplitOriginalCensusR51.canonical_real_iff,
      `Feit.E8NonsplitOriginalCensusR51.canonical_nonreal_iff,
      `Feit.E8NonsplitOriginalCensusR51.Nonreal,
      `Feit.E8NonsplitOriginalCensusR51.NonrealCuspidal,
      `Feit.E8NonsplitOriginalCensusR51.NonrealNoncuspidal,
      `Feit.E8NonsplitOriginalCensusR51.original_nonreal_six,
      `Feit.E8NonsplitOriginalCensusR51.original_nonreal_cuspidal_two,
      `Feit.E8NonsplitOriginalCensusR51.endpoint,
      `Feit.E8NonsplitOriginalCensusR51.endpoint_ne_one,
      `Feit.E8NonsplitOriginalCensusR51.endpoint_injective,
      `Feit.E8NonsplitOriginalCensusR51.endpoint_exhausts,
      `Feit.E8NonsplitOriginalCensusR51.original_nonreal_noncuspidal_four,
      `Feit.E8NonsplitOriginalCensusR51.original_hc_exhausts_four] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8NonsplitOriginalCensusR51

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8NonsplitOriginalCensusR51] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing module data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName}: {declaration} kind={kind}"

feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.IsReal
feit_report_type Feit.E8NonsplitOriginalCensusR51.IsReal
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.original_canonical_conjugation
feit_report_type Feit.E8NonsplitOriginalCensusR51.original_canonical_conjugation
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.canonical_real_iff
feit_report_type Feit.E8NonsplitOriginalCensusR51.canonical_real_iff
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.canonical_nonreal_iff
feit_report_type Feit.E8NonsplitOriginalCensusR51.canonical_nonreal_iff
feit_report_type Feit.E8NonsplitOriginalCensusR51.Nonreal
feit_report_type Feit.E8NonsplitOriginalCensusR51.NonrealCuspidal
feit_report_type Feit.E8NonsplitOriginalCensusR51.NonrealNoncuspidal
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.original_nonreal_six
feit_report_type Feit.E8NonsplitOriginalCensusR51.original_nonreal_six
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.original_nonreal_cuspidal_two
feit_report_type Feit.E8NonsplitOriginalCensusR51.original_nonreal_cuspidal_two
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.endpoint
feit_report_type Feit.E8NonsplitOriginalCensusR51.endpoint
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.endpoint_ne_one
feit_report_type Feit.E8NonsplitOriginalCensusR51.endpoint_ne_one
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.endpoint_injective
feit_report_type Feit.E8NonsplitOriginalCensusR51.endpoint_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.endpoint_exhausts
feit_report_type Feit.E8NonsplitOriginalCensusR51.endpoint_exhausts
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.original_nonreal_noncuspidal_four
feit_report_type Feit.E8NonsplitOriginalCensusR51.original_nonreal_noncuspidal_four
feit_assert_no_direct_conclusion_hypothesis Feit.E8NonsplitOriginalCensusR51.original_hc_exhausts_four
feit_report_type Feit.E8NonsplitOriginalCensusR51.original_hc_exhausts_four
set_option pp.proofs true in
#print Feit.E8NonsplitOriginalCensusR51.original_nonreal_noncuspidal_four
set_option pp.proofs true in
#print Feit.E8NonsplitOriginalCensusR51.original_hc_exhausts_four
