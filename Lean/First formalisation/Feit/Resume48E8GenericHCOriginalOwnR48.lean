import Feit.AxiomGate
import Feit.E8GenericHCOriginalFullActorR48
import Feit.E8SplitPrimeRelativeTypesR48

/-! Only the new original generic E8 HC adapter and finite relative-component
exclusion: three selected serialized values, two module gates/inventories,
two limited direct-premise controls, two bounded type reports and one bounded
definition report. The HC theorem constructs the lower extension, field bound
and pair from the SAME original cited inputs; the relative-type theorem derives
NoExceptionalComponents from actual embedding and published group orders.
G2ParameterParity stays separate. These checks do not inhabit the source
dictionaries or claim complete E8 split-prime. Printed reports may elide terms;
serialized placeholder checks are exact. No old Step1/proof/audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.E8GenericHCOriginalFullActorR48.original_generic_hc_full_actor,
      `Feit.E8SplitPrimeRelativeTypesR48.ComponentSubgroupInput,
      `Feit.E8SplitPrimeRelativeTypesR48.original_no_exceptional_components] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E8GenericHCOriginalFullActorR48
feit_assert_module_axioms Feit.E8SplitPrimeRelativeTypesR48
feit_assert_no_direct_conclusion_hypothesis Feit.E8GenericHCOriginalFullActorR48.original_generic_hc_full_actor
feit_report_type Feit.E8GenericHCOriginalFullActorR48.original_generic_hc_full_actor
feit_assert_no_direct_conclusion_hypothesis Feit.E8SplitPrimeRelativeTypesR48.original_no_exceptional_components
feit_report_type Feit.E8SplitPrimeRelativeTypesR48.original_no_exceptional_components
#print Feit.E8SplitPrimeRelativeTypesR48.ComponentSubgroupInput

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E8GenericHCOriginalFullActorR48,
      `Feit.E8SplitPrimeRelativeTypesR48] do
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
