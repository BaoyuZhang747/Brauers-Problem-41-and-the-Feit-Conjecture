import Feit.AxiomGate
import Feit.TypeA3FullTwistProductR52
import Feit.TypeA3FullTwistScalarR52

/-! First new-only audit: same actual A3 word product and original four-cell scalar. No old audit replay. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.TypeA3FullTwistProductR52.simple,
      `Feit.TypeA3FullTwistProductR52.longestWord,
      `Feit.TypeA3FullTwistProductR52.delta,
      `Feit.TypeA3FullTwistProductR52.jucys,
      `Feit.TypeA3FullTwistProductR52.full_twist_product,
      `Feit.TypeA3FullTwistProductR52.full_twist_image,
      `Feit.TypeA3FullTwistScalarR52.Cells,
      `Feit.TypeA3FullTwistScalarR52.cellContent,
      `Feit.TypeA3FullTwistScalarR52.partitionExponent,
      `Feit.TypeA3FullTwistScalarR52.tableau_exponent_sum,
      `Feit.TypeA3FullTwistScalarR52.generatorSequence,
      `Feit.TypeA3FullTwistScalarR52.generatorSequence_sq,
      `Feit.TypeA3FullTwistScalarR52.murphyWord_eq_jucys,
      `Feit.TypeA3FullTwistScalarR52.additive,
      `Feit.TypeA3FullTwistScalarR52.jucys_normalized,
      `Feit.TypeA3FullTwistScalarR52.normalized_image,
      `Feit.TypeA3FullTwistScalarR52.individual_eigenvalue,
      `Feit.TypeA3FullTwistScalarR52.full_twist_scalar,
      `Feit.TypeA3FullTwistScalarR52.full_twist_component] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TypeA3FullTwistProductR52
feit_assert_module_axioms Feit.TypeA3FullTwistScalarR52
feit_report_type Feit.TypeA3FullTwistProductR52.simple
feit_report_type Feit.TypeA3FullTwistProductR52.longestWord
feit_report_type Feit.TypeA3FullTwistProductR52.delta
feit_report_type Feit.TypeA3FullTwistProductR52.jucys
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistProductR52.full_twist_product
feit_report_type Feit.TypeA3FullTwistProductR52.full_twist_product
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistProductR52.full_twist_image
feit_report_type Feit.TypeA3FullTwistProductR52.full_twist_image
feit_report_type Feit.TypeA3FullTwistScalarR52.Cells
feit_report_type Feit.TypeA3FullTwistScalarR52.cellContent
feit_report_type Feit.TypeA3FullTwistScalarR52.partitionExponent
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistScalarR52.tableau_exponent_sum
feit_report_type Feit.TypeA3FullTwistScalarR52.tableau_exponent_sum
feit_report_type Feit.TypeA3FullTwistScalarR52.generatorSequence
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistScalarR52.generatorSequence_sq
feit_report_type Feit.TypeA3FullTwistScalarR52.generatorSequence_sq
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistScalarR52.murphyWord_eq_jucys
feit_report_type Feit.TypeA3FullTwistScalarR52.murphyWord_eq_jucys
feit_report_type Feit.TypeA3FullTwistScalarR52.additive
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistScalarR52.jucys_normalized
feit_report_type Feit.TypeA3FullTwistScalarR52.jucys_normalized
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistScalarR52.normalized_image
feit_report_type Feit.TypeA3FullTwistScalarR52.normalized_image
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistScalarR52.individual_eigenvalue
feit_report_type Feit.TypeA3FullTwistScalarR52.individual_eigenvalue
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistScalarR52.full_twist_scalar
feit_report_type Feit.TypeA3FullTwistScalarR52.full_twist_scalar
feit_assert_no_direct_conclusion_hypothesis Feit.TypeA3FullTwistScalarR52.full_twist_component
feit_report_type Feit.TypeA3FullTwistScalarR52.full_twist_component
#print Feit.TypeA3FullTwistProductR52.simple
#print Feit.TypeA3FullTwistProductR52.longestWord
#print Feit.TypeA3FullTwistProductR52.delta
#print Feit.TypeA3FullTwistProductR52.jucys
#print Feit.TypeA3FullTwistProductR52.full_twist_product
#print Feit.TypeA3FullTwistProductR52.full_twist_image
#print Feit.TypeA3FullTwistScalarR52.Cells
#print Feit.TypeA3FullTwistScalarR52.cellContent
#print Feit.TypeA3FullTwistScalarR52.partitionExponent
#print Feit.TypeA3FullTwistScalarR52.tableau_exponent_sum
#print Feit.TypeA3FullTwistScalarR52.generatorSequence
#print Feit.TypeA3FullTwistScalarR52.generatorSequence_sq
#print Feit.TypeA3FullTwistScalarR52.murphyWord_eq_jucys
#print Feit.TypeA3FullTwistScalarR52.additive
#print Feit.TypeA3FullTwistScalarR52.jucys_normalized
#print Feit.TypeA3FullTwistScalarR52.normalized_image
#print Feit.TypeA3FullTwistScalarR52.individual_eigenvalue
#print Feit.TypeA3FullTwistScalarR52.full_twist_scalar
#print Feit.TypeA3FullTwistScalarR52.full_twist_component

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TypeA3FullTwistProductR52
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
run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TypeA3FullTwistScalarR52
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
