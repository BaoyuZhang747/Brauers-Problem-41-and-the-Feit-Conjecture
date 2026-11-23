import Feit.AxiomGate
import Feit.B3MixedOriginalNinthLowerR51
import Feit.B3MixedOriginalNinthMatchedR51
import Feit.B3MixedOriginalNinthHCR51

/-! First new-only original ninth lower, natural-actor matching and HC dispatcher audit. Three values/types/limited direct controls and three complete module inventories/axiom gates. HCFieldModel/HCUpper have separate first-own records and are not replayed. Full census and original source application remain separate. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 20000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
    `Feit.B3MixedOriginalNinthLowerR51.original_ninth_lower,
    `Feit.B3MixedOriginalNinthMatchedR51.original_ninth_matched,
    `Feit.B3MixedOriginalNinthHCR51.original_ninth_from_HC] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3MixedOriginalNinthLowerR51
feit_assert_module_axioms Feit.B3MixedOriginalNinthMatchedR51
feit_assert_module_axioms Feit.B3MixedOriginalNinthHCR51
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalNinthLowerR51.original_ninth_lower
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalNinthMatchedR51.original_ninth_matched
feit_assert_no_direct_conclusion_hypothesis Feit.B3MixedOriginalNinthHCR51.original_ninth_from_HC
feit_report_type Feit.B3MixedOriginalNinthLowerR51.original_ninth_lower
feit_report_type Feit.B3MixedOriginalNinthMatchedR51.original_ninth_matched
feit_report_type Feit.B3MixedOriginalNinthHCR51.original_ninth_from_HC

run_cmd do
  let environment ← getEnv
  for moduleName in #[
    `Feit.B3MixedOriginalNinthLowerR51,
    `Feit.B3MixedOriginalNinthMatchedR51,
    `Feit.B3MixedOriginalNinthHCR51] do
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
