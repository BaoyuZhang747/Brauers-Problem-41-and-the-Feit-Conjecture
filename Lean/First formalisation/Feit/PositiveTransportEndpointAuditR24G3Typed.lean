import Feit.AxiomGate
import Feit.CarterPositiveTransportR24

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section

feit_assert_module_axioms Feit.CarterPositiveTransportR24

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.CarterPositiveTransportR24] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CarterPositiveTransportR24.exists_positive_transport
feit_report_type Feit.CarterPositiveTransportR24.exists_positive_transport
feit_report_type Feit.CarterPositiveTransportR24.CoefficientResponses
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterPositiveTransportR24.CoefficientResponses"
set_option pp.explicit false in
set_option pp.fullNames true in
set_option pp.funBinderTypes true in
#print Feit.CarterPositiveTransportR24.CoefficientResponses
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterPositiveTransportR24.CoefficientResponses"
