import Feit.AxiomGate
import Feit.E6FaithfulOddLowerR54

/-! First new-only audit of the faithful EF4 same central line and literal carrier construction.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.E6FaithfulOddLowerR54.center_fixed,
      `Feit.E6FaithfulOddLowerR54.centerEquiv,
      `Feit.E6FaithfulOddLowerR54.centralLine,
      `Feit.E6FaithfulOddLowerR54.centralLine_value,
      `Feit.E6FaithfulOddLowerR54.generator_centralizes,
      `Feit.E6FaithfulOddLowerR54.centralLine_field,
      `Feit.E6FaithfulOddLowerR54.exists_central_lower] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.E6FaithfulOddLowerR54
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulOddLowerR54.center_fixed
feit_report_type Feit.E6FaithfulOddLowerR54.center_fixed
#print Feit.E6FaithfulOddLowerR54.center_fixed
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulOddLowerR54.centerEquiv
feit_report_type Feit.E6FaithfulOddLowerR54.centerEquiv
#print Feit.E6FaithfulOddLowerR54.centerEquiv
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulOddLowerR54.centralLine
feit_report_type Feit.E6FaithfulOddLowerR54.centralLine
#print Feit.E6FaithfulOddLowerR54.centralLine
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulOddLowerR54.centralLine_value
feit_report_type Feit.E6FaithfulOddLowerR54.centralLine_value
#print Feit.E6FaithfulOddLowerR54.centralLine_value
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulOddLowerR54.generator_centralizes
feit_report_type Feit.E6FaithfulOddLowerR54.generator_centralizes
#print Feit.E6FaithfulOddLowerR54.generator_centralizes
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulOddLowerR54.centralLine_field
feit_report_type Feit.E6FaithfulOddLowerR54.centralLine_field
#print Feit.E6FaithfulOddLowerR54.centralLine_field
feit_assert_no_direct_conclusion_hypothesis Feit.E6FaithfulOddLowerR54.exists_central_lower
feit_report_type Feit.E6FaithfulOddLowerR54.exists_central_lower
#print Feit.E6FaithfulOddLowerR54.exists_central_lower


run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.E6FaithfulOddLowerR54] do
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

