import Feit.AxiomGate
import Feit.OddDOriginalRationalSwapR54

/-! First new-only audit of the original case-B determinant-vector and rational Lang swap.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.OddDOriginalRationalSwapR54.exists_even_pairing_one, `Feit.OddDOriginalRationalSwapR54.exists_original_rational_swap] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalRationalSwapR54
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRationalSwapR54.exists_even_pairing_one
feit_report_type Feit.OddDOriginalRationalSwapR54.exists_even_pairing_one
#print Feit.OddDOriginalRationalSwapR54.exists_even_pairing_one
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRationalSwapR54.exists_original_rational_swap
feit_report_type Feit.OddDOriginalRationalSwapR54.exists_original_rational_swap
#print Feit.OddDOriginalRationalSwapR54.exists_original_rational_swap

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalRationalSwapR54] do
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
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing complete-inventory value {declaration}"
      unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
        throwError "Complete-inventory expression contains a placeholder: {declaration}"

