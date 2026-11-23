import Feit.AxiomGate
import Feit.OriginalCentralTwistPacketR57

/-! First new-only audit of the same-rho central-twist restriction-packet join.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OriginalCentralTwistPacketR57.pairing_eq,
      `Feit.OriginalCentralTwistPacketR57.liesAbove_iff,
      `Feit.OriginalCentralTwistPacketR57.packet_image,
      `Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv,
      `Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv_apply,
      `Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv_symm_apply] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OriginalCentralTwistPacketR57
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalCentralTwistPacketR57.pairing_eq
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalCentralTwistPacketR57.liesAbove_iff
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalCentralTwistPacketR57.packet_image
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv_apply
feit_assert_no_direct_conclusion_hypothesis Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv_symm_apply
feit_report_type Feit.OriginalCentralTwistPacketR57.pairing_eq
#print Feit.OriginalCentralTwistPacketR57.pairing_eq
feit_report_type Feit.OriginalCentralTwistPacketR57.liesAbove_iff
#print Feit.OriginalCentralTwistPacketR57.liesAbove_iff
feit_report_type Feit.OriginalCentralTwistPacketR57.packet_image
#print Feit.OriginalCentralTwistPacketR57.packet_image
feit_report_type Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv
#print Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv
feit_report_type Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv_apply
#print Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv_apply
feit_report_type Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv_symm_apply
#print Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv_symm_apply

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OriginalCentralTwistPacketR57.pairing_eq,
      `Feit.OriginalCentralTwistPacketR57.liesAbove_iff,
      `Feit.OriginalCentralTwistPacketR57.packet_image,
      `Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv,
      `Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv_apply,
      `Feit.OriginalCentralTwistPacketR57.packetGaloisEquiv_symm_apply] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OriginalCentralTwistPacketR57] do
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

