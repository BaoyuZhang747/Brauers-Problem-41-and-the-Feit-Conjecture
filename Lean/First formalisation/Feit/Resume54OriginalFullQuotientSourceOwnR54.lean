import Feit.AxiomGate
import Feit.OriginalFullQuotientSourceR54

/-! First new-only audit of the actual inflated-character central-quotient attachment.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OriginalFullQuotientSourceR54.quotientActor_eq_full,
      `Feit.OriginalFullQuotientSourceR54.fullQuotient,
      `Feit.OriginalFullQuotientSourceR54.inflation_kernel_le,
      `Feit.OriginalFullQuotientSourceR54.prescribedQuotient,
      `Feit.OriginalFullQuotientSourceR54.quotient_fullStabilizer,
      `Feit.OriginalFullQuotientSourceR54.sourceCondition_on_quotient] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OriginalFullQuotientSourceR54
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalFullQuotientSourceR54.quotientActor_eq_full
feit_report_type Feit.OriginalFullQuotientSourceR54.quotientActor_eq_full
#print Feit.OriginalFullQuotientSourceR54.quotientActor_eq_full
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalFullQuotientSourceR54.fullQuotient
feit_report_type Feit.OriginalFullQuotientSourceR54.fullQuotient
#print Feit.OriginalFullQuotientSourceR54.fullQuotient
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalFullQuotientSourceR54.inflation_kernel_le
feit_report_type Feit.OriginalFullQuotientSourceR54.inflation_kernel_le
#print Feit.OriginalFullQuotientSourceR54.inflation_kernel_le
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalFullQuotientSourceR54.prescribedQuotient
feit_report_type Feit.OriginalFullQuotientSourceR54.prescribedQuotient
#print Feit.OriginalFullQuotientSourceR54.prescribedQuotient
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalFullQuotientSourceR54.quotient_fullStabilizer
feit_report_type Feit.OriginalFullQuotientSourceR54.quotient_fullStabilizer
#print Feit.OriginalFullQuotientSourceR54.quotient_fullStabilizer
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalFullQuotientSourceR54.sourceCondition_on_quotient
feit_report_type Feit.OriginalFullQuotientSourceR54.sourceCondition_on_quotient
#print Feit.OriginalFullQuotientSourceR54.sourceCondition_on_quotient

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OriginalFullQuotientSourceR54] do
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

