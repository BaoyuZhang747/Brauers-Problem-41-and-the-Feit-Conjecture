import Feit.AxiomGate
import Feit.HigherBSingletonOriginalOmegaR55

/-! First new-only audit of the spinor restriction on the actual normal subgroup.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.HigherBSingletonOriginalOmegaR55.omegaSO,
      `Feit.HigherBSingletonOriginalOmegaR55.omegaSO_field,
      `Feit.HigherBSingletonOriginalOmegaR55.omega,
      `Feit.HigherBSingletonOriginalOmegaR55.omega_le_normal,
      `Feit.HigherBSingletonOriginalOmegaR55.omega_normal,
      `Feit.HigherBSingletonOriginalOmegaR55.TaylorKernelStatement,
      `Feit.HigherBSingletonOriginalOmegaR55.spinor_kernel,
      `Feit.HigherBSingletonOriginalOmegaR55.special_mem_omega] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonOriginalOmegaR55
feit_report_type Feit.HigherBSingletonOriginalOmegaR55.omegaSO
#print Feit.HigherBSingletonOriginalOmegaR55.omegaSO

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOriginalOmegaR55.omegaSO_field
feit_report_type Feit.HigherBSingletonOriginalOmegaR55.omegaSO_field
#print Feit.HigherBSingletonOriginalOmegaR55.omegaSO_field

feit_report_type Feit.HigherBSingletonOriginalOmegaR55.omega
#print Feit.HigherBSingletonOriginalOmegaR55.omega

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOriginalOmegaR55.omega_le_normal
feit_report_type Feit.HigherBSingletonOriginalOmegaR55.omega_le_normal
#print Feit.HigherBSingletonOriginalOmegaR55.omega_le_normal

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOriginalOmegaR55.omega_normal
feit_report_type Feit.HigherBSingletonOriginalOmegaR55.omega_normal
#print Feit.HigherBSingletonOriginalOmegaR55.omega_normal

feit_report_type Feit.HigherBSingletonOriginalOmegaR55.TaylorKernelStatement
#print Feit.HigherBSingletonOriginalOmegaR55.TaylorKernelStatement

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOriginalOmegaR55.spinor_kernel
feit_report_type Feit.HigherBSingletonOriginalOmegaR55.spinor_kernel
#print Feit.HigherBSingletonOriginalOmegaR55.spinor_kernel

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonOriginalOmegaR55.special_mem_omega
feit_report_type Feit.HigherBSingletonOriginalOmegaR55.special_mem_omega
#print Feit.HigherBSingletonOriginalOmegaR55.special_mem_omega

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.HigherBSingletonOriginalOmegaR55.omegaSO,
      `Feit.HigherBSingletonOriginalOmegaR55.omegaSO_field,
      `Feit.HigherBSingletonOriginalOmegaR55.omega,
      `Feit.HigherBSingletonOriginalOmegaR55.omega_le_normal,
      `Feit.HigherBSingletonOriginalOmegaR55.omega_normal,
      `Feit.HigherBSingletonOriginalOmegaR55.TaylorKernelStatement,
      `Feit.HigherBSingletonOriginalOmegaR55.spinor_kernel,
      `Feit.HigherBSingletonOriginalOmegaR55.special_mem_omega] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonOriginalOmegaR55] do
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

