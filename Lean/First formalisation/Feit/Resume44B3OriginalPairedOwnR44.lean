import Feit.AxiomGate
import Feit.B3OddMiddleDualityR44
import Feit.B3OriginalPairedQuadraticR44
import Feit.B3FaithfulOriginalPairedR44

open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 1000000
set_option pp.deepTerms false
set_option pp.universes false
noncomputable section

/-! Only twelve declarations in the three new R44 middle/actual-pair/final modules. -/

run_cmd do
  for declaration in #[`Feit.B3OddMiddleDualityR44.middle, `Feit.B3OddMiddleDualityR44.mem_middle, `Feit.B3OddMiddleDualityR44.commutes_right, `Feit.B3OddMiddleDualityR44.mapElement, `Feit.B3OddMiddleDualityR44.mapElement_left, `Feit.B3OddMiddleDualityR44.mapElement_right, `Feit.B3OddMiddleDualityR44.automorphism, `Feit.B3OddMiddleDualityR44.normal_map, `Feit.B3OddMiddleDualityR44.quotient_fixed, `Feit.B3OddMiddleDualityR44.duality_on_normal, `Feit.B3OriginalPairedQuadraticR44.finrank_le_two, `Feit.B3FaithfulOriginalPairedR44.original_realization] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.B3OddMiddleDualityR44
feit_assert_module_axioms Feit.B3OriginalPairedQuadraticR44
feit_assert_module_axioms Feit.B3FaithfulOriginalPairedR44

feit_assert_no_direct_conclusion_hypothesis Feit.B3OddMiddleDualityR44.middle
feit_report_type Feit.B3OddMiddleDualityR44.middle
feit_assert_no_direct_conclusion_hypothesis Feit.B3OddMiddleDualityR44.mem_middle
feit_report_type Feit.B3OddMiddleDualityR44.mem_middle
feit_assert_no_direct_conclusion_hypothesis Feit.B3OddMiddleDualityR44.commutes_right
feit_report_type Feit.B3OddMiddleDualityR44.commutes_right
-- mapElement is the data endofunction B -> B: its input element is not a
-- proof of a desired proposition. Structural/value/type/axiom checks remain.
feit_report_type Feit.B3OddMiddleDualityR44.mapElement
feit_assert_no_direct_conclusion_hypothesis Feit.B3OddMiddleDualityR44.mapElement_left
feit_report_type Feit.B3OddMiddleDualityR44.mapElement_left
feit_assert_no_direct_conclusion_hypothesis Feit.B3OddMiddleDualityR44.mapElement_right
feit_report_type Feit.B3OddMiddleDualityR44.mapElement_right
feit_assert_no_direct_conclusion_hypothesis Feit.B3OddMiddleDualityR44.automorphism
feit_report_type Feit.B3OddMiddleDualityR44.automorphism
feit_assert_no_direct_conclusion_hypothesis Feit.B3OddMiddleDualityR44.normal_map
feit_report_type Feit.B3OddMiddleDualityR44.normal_map
feit_assert_no_direct_conclusion_hypothesis Feit.B3OddMiddleDualityR44.quotient_fixed
feit_report_type Feit.B3OddMiddleDualityR44.quotient_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.B3OddMiddleDualityR44.duality_on_normal
feit_report_type Feit.B3OddMiddleDualityR44.duality_on_normal
feit_assert_no_direct_conclusion_hypothesis Feit.B3OriginalPairedQuadraticR44.finrank_le_two
feit_report_type Feit.B3OriginalPairedQuadraticR44.finrank_le_two
feit_assert_no_direct_conclusion_hypothesis Feit.B3FaithfulOriginalPairedR44.original_realization
feit_report_type Feit.B3FaithfulOriginalPairedR44.original_realization

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.B3OddMiddleDualityR44, `Feit.B3OriginalPairedQuadraticR44, `Feit.B3FaithfulOriginalPairedR44] do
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
