import Feit.AxiomGate
import Feit.E7A1D6OriginalHCLabelsR55

/-! First new-only audit of the same-group HC/Jordan label composition. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7A1D6OriginalHCLabelsR55.jordanLabels, `Feit.E7A1D6OriginalHCLabelsR55.series_card, `Feit.E7A1D6OriginalHCLabelsR55.hcCharacter, `Feit.E7A1D6OriginalHCLabelsR55.hcCharacter_injective, `Feit.E7A1D6OriginalHCLabelsR55.hcMap, `Feit.E7A1D6OriginalHCLabelsR55.hcMap_bijective, `Feit.E7A1D6OriginalHCLabelsR55.hcLabels, `Feit.E7A1D6OriginalHCLabelsR55.hcLabels_principal, `Feit.E7A1D6OriginalHCLabelsR55.hcLabels_nonlinear] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7A1D6OriginalHCLabelsR55
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalHCLabelsR55.series_card
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalHCLabelsR55.hcCharacter_injective
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalHCLabelsR55.hcMap_bijective
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalHCLabelsR55.hcLabels_principal
feit_assert_no_direct_conclusion_hypothesis Feit.E7A1D6OriginalHCLabelsR55.hcLabels_nonlinear

feit_report_type Feit.E7A1D6OriginalHCLabelsR55.jordanLabels
#print Feit.E7A1D6OriginalHCLabelsR55.jordanLabels

feit_report_type Feit.E7A1D6OriginalHCLabelsR55.series_card
#print Feit.E7A1D6OriginalHCLabelsR55.series_card

feit_report_type Feit.E7A1D6OriginalHCLabelsR55.hcCharacter
#print Feit.E7A1D6OriginalHCLabelsR55.hcCharacter

feit_report_type Feit.E7A1D6OriginalHCLabelsR55.hcCharacter_injective
#print Feit.E7A1D6OriginalHCLabelsR55.hcCharacter_injective

feit_report_type Feit.E7A1D6OriginalHCLabelsR55.hcMap
#print Feit.E7A1D6OriginalHCLabelsR55.hcMap

feit_report_type Feit.E7A1D6OriginalHCLabelsR55.hcMap_bijective
#print Feit.E7A1D6OriginalHCLabelsR55.hcMap_bijective

feit_report_type Feit.E7A1D6OriginalHCLabelsR55.hcLabels
#print Feit.E7A1D6OriginalHCLabelsR55.hcLabels

feit_report_type Feit.E7A1D6OriginalHCLabelsR55.hcLabels_principal
#print Feit.E7A1D6OriginalHCLabelsR55.hcLabels_principal

feit_report_type Feit.E7A1D6OriginalHCLabelsR55.hcLabels_nonlinear
#print Feit.E7A1D6OriginalHCLabelsR55.hcLabels_nonlinear

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7A1D6OriginalHCLabelsR55] do
    let some moduleIndex := environment.getModuleIdx? moduleName
      | throwError "Missing inventory module {moduleName}"
    let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
      | throwError "Missing inventory data {moduleName}"
    for declaration in moduleData.constNames do
      let info ← getConstInfo declaration
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
        throwError "Inventory type contains a placeholder: {declaration}"
      if let some value := info.value? (allowOpaque := true) then
        unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
          throwError "Inventory value contains a placeholder: {declaration}"
      let kind := match info with
        | .thmInfo _ => "theorem"
        | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque"
        | .defnInfo _ => "definition"
        | _ => "type"
      logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
