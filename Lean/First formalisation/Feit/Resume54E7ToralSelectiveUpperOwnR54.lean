import Feit.AxiomGate
import Feit.E7ToralSelectiveMiddleR54
import Feit.E7ToralTwoPrimeUpperR54

/-! First new-only audit of selective middle and same-X conductor composition. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.E7ToralSelectiveMiddleR54.exists_extension_same_field_on_middle,
      `Feit.E7ToralTwoPrimeUpperR54.middle_quotient_card,
      `Feit.E7ToralTwoPrimeUpperR54.exists_selected_upper,
      `Feit.E7ToralTwoPrimeUpperR54.exists_upper_twentyFour,
      `Feit.E7ToralTwoPrimeUpperR54.exists_upper_twentyFour_prime] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E7ToralSelectiveMiddleR54
feit_assert_module_axioms Feit.E7ToralTwoPrimeUpperR54
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralSelectiveMiddleR54.exists_extension_same_field_on_middle
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralTwoPrimeUpperR54.middle_quotient_card
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralTwoPrimeUpperR54.exists_selected_upper
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralTwoPrimeUpperR54.exists_upper_twentyFour
feit_assert_no_direct_conclusion_hypothesis Feit.E7ToralTwoPrimeUpperR54.exists_upper_twentyFour_prime

feit_report_type Feit.E7ToralSelectiveMiddleR54.exists_extension_same_field_on_middle
#print Feit.E7ToralSelectiveMiddleR54.exists_extension_same_field_on_middle
feit_report_type Feit.E7ToralTwoPrimeUpperR54.middle_quotient_card
#print Feit.E7ToralTwoPrimeUpperR54.middle_quotient_card
feit_report_type Feit.E7ToralTwoPrimeUpperR54.exists_selected_upper
#print Feit.E7ToralTwoPrimeUpperR54.exists_selected_upper
feit_report_type Feit.E7ToralTwoPrimeUpperR54.exists_upper_twentyFour
#print Feit.E7ToralTwoPrimeUpperR54.exists_upper_twentyFour
feit_report_type Feit.E7ToralTwoPrimeUpperR54.exists_upper_twentyFour_prime
#print Feit.E7ToralTwoPrimeUpperR54.exists_upper_twentyFour_prime

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E7ToralSelectiveMiddleR54, `Feit.E7ToralTwoPrimeUpperR54] do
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
