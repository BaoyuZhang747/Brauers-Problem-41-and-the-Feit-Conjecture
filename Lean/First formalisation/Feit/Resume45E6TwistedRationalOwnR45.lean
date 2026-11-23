import Feit.AxiomGate
import Feit.E6TwistedOriginalRationalRangeR45
import Feit.E6TwistedOriginalBorelMatchedR45

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false

/-! Two new original twisted E6 modules only: eight serialized type/value
checks and direct-premise controls, three qualified type reports and two
module inventories. Source applicability and twenty-label exhaustion remain
separate. No previous successful audit is replayed. -/

run_cmd do
  for declaration in #[`Feit.E6TwistedOriginalRationalRangeR45.rationalExtension_restrict, `Feit.E6TwistedOriginalRationalRangeR45.complexExtension_restrict, `Feit.E6TwistedOriginalRationalRangeR45.complexExtension_irreducible, `Feit.E6TwistedOriginalRationalRangeR45.character_value, `Feit.E6TwistedOriginalRationalRangeR45.character_field, `Feit.E6TwistedOriginalRationalRangeR45.character_inl, `Feit.E6TwistedOriginalRationalRangeR45.exists_original_rational_extension, `Feit.E6TwistedOriginalBorelMatchedR45.original_twisted_rational_matched] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6TwistedOriginalRationalRangeR45
feit_assert_module_axioms Feit.E6TwistedOriginalBorelMatchedR45

feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalRationalRangeR45.rationalExtension_restrict
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalRationalRangeR45.complexExtension_restrict
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalRationalRangeR45.complexExtension_irreducible
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalRationalRangeR45.character_value
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalRationalRangeR45.character_field
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalRationalRangeR45.character_inl
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalRationalRangeR45.exists_original_rational_extension
feit_assert_no_direct_conclusion_hypothesis Feit.E6TwistedOriginalBorelMatchedR45.original_twisted_rational_matched

feit_report_type Feit.E6TwistedOriginalRationalRangeR45.complexExtension_irreducible
feit_report_type Feit.E6TwistedOriginalRationalRangeR45.exists_original_rational_extension
feit_report_type Feit.E6TwistedOriginalBorelMatchedR45.original_twisted_rational_matched

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6TwistedOriginalRationalRangeR45, `Feit.E6TwistedOriginalBorelMatchedR45] do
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
