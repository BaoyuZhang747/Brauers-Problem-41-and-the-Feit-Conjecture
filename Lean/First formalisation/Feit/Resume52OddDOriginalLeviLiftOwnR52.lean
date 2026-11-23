import Feit.AxiomGate
import Feit.OddDOriginalLeviLiftR52

/-! First new-only audit of the four original graph12 Levi-lift declarations.
The retained R50 modules are reused and are not re-audited. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[
      `Feit.OddDOriginalLeviLiftR52.levi_transport_of_corrected_stability,
      `Feit.OddDOriginalLeviLiftR52.exists_original_geometric_lift,
      `Feit.OddDOriginalLeviLiftR52.original_dual_conjugator_normalizes,
      `Feit.OddDOriginalLeviLiftR52.exists_original_pair_lift] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalLeviLiftR52
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLeviLiftR52.levi_transport_of_corrected_stability
feit_report_type Feit.OddDOriginalLeviLiftR52.levi_transport_of_corrected_stability
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLeviLiftR52.exists_original_geometric_lift
feit_report_type Feit.OddDOriginalLeviLiftR52.exists_original_geometric_lift
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLeviLiftR52.original_dual_conjugator_normalizes
feit_report_type Feit.OddDOriginalLeviLiftR52.original_dual_conjugator_normalizes
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLeviLiftR52.exists_original_pair_lift
feit_report_type Feit.OddDOriginalLeviLiftR52.exists_original_pair_lift
#print Feit.OddDOriginalLeviLiftR52.levi_transport_of_corrected_stability
#print Feit.OddDOriginalLeviLiftR52.exists_original_geometric_lift
#print Feit.OddDOriginalLeviLiftR52.original_dual_conjugator_normalizes
#print Feit.OddDOriginalLeviLiftR52.exists_original_pair_lift

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalLeviLiftR52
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
