import Feit.AxiomGate
import Feit.CarterPositiveTransportFamilyR24
import Feit.CarterPositiveTransportResponseR24

open Lean Meta Elab Command
set_option pp.maxSteps 1000000
set_option pp.deepTerms true
set_option pp.universes true
noncomputable section

feit_assert_module_axioms Feit.CarterPositiveTransportFamilyR24
feit_assert_module_axioms Feit.CarterPositiveTransportResponseR24

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.CarterPositiveTransportFamilyR24, `Feit.CarterPositiveTransportResponseR24] do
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
feit_assert_no_direct_conclusion_hypothesis Feit.CarterPositiveTransportFamilyR24.exists_transport_family
feit_report_type Feit.CarterPositiveTransportFamilyR24.exists_transport_family
feit_assert_no_direct_conclusion_hypothesis Feit.CarterPositiveTransportFamilyR24.inducedExtension_inl
feit_report_type Feit.CarterPositiveTransportFamilyR24.inducedExtension_inl
feit_assert_no_direct_conclusion_hypothesis Feit.CarterPositiveTransportFamilyR24.inducedExtension_generator
feit_report_type Feit.CarterPositiveTransportFamilyR24.inducedExtension_generator
feit_assert_no_direct_conclusion_hypothesis Feit.CarterPositiveTransportResponseR24.exists_coefficient_response
feit_report_type Feit.CarterPositiveTransportResponseR24.exists_coefficient_response
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily
feit_report_type Feit.CarterPositiveTransportFamilyR24.inducedExtension
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.mk
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.T
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.hTall
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.hlin
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.positive
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.extreme
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.A
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.parameter
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.supported
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.nonzero
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.positive_parameter
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.quadratic
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.independent
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.Q
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.Q_value
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.Q_period
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.tau
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.root_action
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.generator_action
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.matrix_preserved
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.parameter_preserved
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.Phi
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.Phi_generator
feit_report_type Feit.CarterPositiveTransportFamilyR24.TransportFamily.Phi_action
run_cmd do
  logInfo "FEIT_BODY_BEGIN Feit.CarterPositiveTransportFamilyR24.inducedExtension"
set_option pp.explicit true in
#print Feit.CarterPositiveTransportFamilyR24.inducedExtension
run_cmd do
  logInfo "FEIT_BODY_END Feit.CarterPositiveTransportFamilyR24.inducedExtension"
