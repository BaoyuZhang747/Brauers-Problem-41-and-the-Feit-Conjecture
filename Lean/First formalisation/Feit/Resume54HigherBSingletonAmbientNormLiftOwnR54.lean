import Feit.AxiomGate
import Feit.HigherBSingletonAmbientNormLiftR54

/-! First new-only audit of the actual quadratic inclusion and same singleton SL3 norm.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonAmbientNormLiftR54.block,
      `Feit.HigherBSingletonAmbientNormLiftR54.ambientTorus,
      `Feit.HigherBSingletonAmbientNormLiftR54.primeTorus,
      `Feit.HigherBSingletonAmbientNormLiftR54.rootOne,
      `Feit.HigherBSingletonAmbientNormLiftR54.thirdTorus,
      `Feit.HigherBSingletonAmbientNormLiftR54.ambient_base,
      `Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_prime,
      `Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_root,
      `Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_third,
      `Feit.HigherBSingletonAmbientNormLiftR54.field_torus,
      `Feit.HigherBSingletonAmbientNormLiftR54.field_commutes_prime,
      `Feit.HigherBSingletonAmbientNormLiftR54.field_third,
      `Feit.HigherBSingletonAmbientNormLiftR54.exists_original_lift] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonAmbientNormLiftR54
feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.block
#print Feit.HigherBSingletonAmbientNormLiftR54.block

feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.ambientTorus
#print Feit.HigherBSingletonAmbientNormLiftR54.ambientTorus

feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.primeTorus
#print Feit.HigherBSingletonAmbientNormLiftR54.primeTorus

feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.rootOne
#print Feit.HigherBSingletonAmbientNormLiftR54.rootOne

feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.thirdTorus
#print Feit.HigherBSingletonAmbientNormLiftR54.thirdTorus

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonAmbientNormLiftR54.ambient_base
feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.ambient_base
#print Feit.HigherBSingletonAmbientNormLiftR54.ambient_base

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_prime
feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_prime
#print Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_prime

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_root
feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_root
#print Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_root

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_third
feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_third
#print Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_third

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonAmbientNormLiftR54.field_torus
feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.field_torus
#print Feit.HigherBSingletonAmbientNormLiftR54.field_torus

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonAmbientNormLiftR54.field_commutes_prime
feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.field_commutes_prime
#print Feit.HigherBSingletonAmbientNormLiftR54.field_commutes_prime

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonAmbientNormLiftR54.field_third
feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.field_third
#print Feit.HigherBSingletonAmbientNormLiftR54.field_third

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonAmbientNormLiftR54.exists_original_lift
feit_report_type Feit.HigherBSingletonAmbientNormLiftR54.exists_original_lift
#print Feit.HigherBSingletonAmbientNormLiftR54.exists_original_lift

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonAmbientNormLiftR54.block,
      `Feit.HigherBSingletonAmbientNormLiftR54.ambientTorus,
      `Feit.HigherBSingletonAmbientNormLiftR54.primeTorus,
      `Feit.HigherBSingletonAmbientNormLiftR54.rootOne,
      `Feit.HigherBSingletonAmbientNormLiftR54.thirdTorus,
      `Feit.HigherBSingletonAmbientNormLiftR54.ambient_base,
      `Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_prime,
      `Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_root,
      `Feit.HigherBSingletonAmbientNormLiftR54.ambient_commutes_third,
      `Feit.HigherBSingletonAmbientNormLiftR54.field_torus,
      `Feit.HigherBSingletonAmbientNormLiftR54.field_commutes_prime,
      `Feit.HigherBSingletonAmbientNormLiftR54.field_third,
      `Feit.HigherBSingletonAmbientNormLiftR54.exists_original_lift] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonAmbientNormLiftR54] do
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

