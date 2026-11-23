import Feit.AxiomGate
import Feit.HigherBSingletonOrthogonalFieldModelR55

/-! First new-only audit of the concrete split-Q group semidirect its actual field action.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.HigherBSingletonOrthogonalFieldModelR55.fieldAutomorphism,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.Model,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.iota,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.phi,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.normal,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.iota_injective,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.iota_mem_normal,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.field_covariance,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.root_covariance,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.normal_complement,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.phi_order_finrank,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.phi_order] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonOrthogonalFieldModelR55
feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.fieldAutomorphism
#print Feit.HigherBSingletonOrthogonalFieldModelR55.fieldAutomorphism

feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.Model
#print Feit.HigherBSingletonOrthogonalFieldModelR55.Model

feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.iota
#print Feit.HigherBSingletonOrthogonalFieldModelR55.iota

feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.phi
#print Feit.HigherBSingletonOrthogonalFieldModelR55.phi

feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.normal
#print Feit.HigherBSingletonOrthogonalFieldModelR55.normal

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOrthogonalFieldModelR55.iota_injective
feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.iota_injective
#print Feit.HigherBSingletonOrthogonalFieldModelR55.iota_injective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOrthogonalFieldModelR55.iota_mem_normal
feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.iota_mem_normal
#print Feit.HigherBSingletonOrthogonalFieldModelR55.iota_mem_normal

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOrthogonalFieldModelR55.field_covariance
feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.field_covariance
#print Feit.HigherBSingletonOrthogonalFieldModelR55.field_covariance

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOrthogonalFieldModelR55.root_covariance
feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.root_covariance
#print Feit.HigherBSingletonOrthogonalFieldModelR55.root_covariance

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOrthogonalFieldModelR55.normal_complement
feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.normal_complement
#print Feit.HigherBSingletonOrthogonalFieldModelR55.normal_complement

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOrthogonalFieldModelR55.phi_order_finrank
feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.phi_order_finrank
#print Feit.HigherBSingletonOrthogonalFieldModelR55.phi_order_finrank

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOrthogonalFieldModelR55.phi_order
feit_report_type Feit.HigherBSingletonOrthogonalFieldModelR55.phi_order
#print Feit.HigherBSingletonOrthogonalFieldModelR55.phi_order

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.HigherBSingletonOrthogonalFieldModelR55.fieldAutomorphism,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.Model,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.iota,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.phi,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.normal,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.iota_injective,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.iota_mem_normal,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.field_covariance,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.root_covariance,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.normal_complement,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.phi_order_finrank,
      `Feit.HigherBSingletonOrthogonalFieldModelR55.phi_order] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonOrthogonalFieldModelR55] do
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

