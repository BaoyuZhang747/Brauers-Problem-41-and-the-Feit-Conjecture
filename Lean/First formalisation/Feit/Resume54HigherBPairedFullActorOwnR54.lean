import Feit.AxiomGate
import Feit.HigherBPairedFullActorR54

/-! First new-only audit of the original higher-B full actor join.
Five exact theorem values/types, five controls and whole module inventory.
Same-character interpretation premises and printed limits remain explicit. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.HigherBPairedFullActorR54.actual_centralizer,
      `Feit.HigherBPairedFullActorR54.generator_commutes_of_fixed,
      `Feit.HigherBPairedFullActorR54.generator_commutes_center,
      `Feit.HigherBPairedFullActorR54.original_odd_realization,
      `Feit.HigherBPairedFullActorR54.original_even_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBPairedFullActorR54
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedFullActorR54.actual_centralizer
feit_report_type Feit.HigherBPairedFullActorR54.actual_centralizer
#print Feit.HigherBPairedFullActorR54.actual_centralizer
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedFullActorR54.generator_commutes_of_fixed
feit_report_type Feit.HigherBPairedFullActorR54.generator_commutes_of_fixed
#print Feit.HigherBPairedFullActorR54.generator_commutes_of_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedFullActorR54.generator_commutes_center
feit_report_type Feit.HigherBPairedFullActorR54.generator_commutes_center
#print Feit.HigherBPairedFullActorR54.generator_commutes_center
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedFullActorR54.original_odd_realization
feit_report_type Feit.HigherBPairedFullActorR54.original_odd_realization
#print Feit.HigherBPairedFullActorR54.original_odd_realization
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBPairedFullActorR54.original_even_realization
feit_report_type Feit.HigherBPairedFullActorR54.original_even_realization
#print Feit.HigherBPairedFullActorR54.original_even_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBPairedFullActorR54] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains placeholder: {declaration}"
