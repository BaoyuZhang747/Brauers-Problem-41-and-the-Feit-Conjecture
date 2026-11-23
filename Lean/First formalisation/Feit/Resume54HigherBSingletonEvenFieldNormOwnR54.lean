import Feit.AxiomGate
import Feit.HigherBSingletonEvenFieldNormR54

/-! First new-only audit of the actual quadratic inclusion and same singleton SL3 norm.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonEvenFieldNormR54.quadratic_mem_range,
      `Feit.HigherBSingletonEvenFieldNormR54.quadraticEmbedding,
      `Feit.HigherBSingletonEvenFieldNormR54.quadraticEmbedding_apply,
      `Feit.HigherBSingletonEvenFieldNormR54.torusSL,
      `Feit.HigherBSingletonEvenFieldNormR54.torusSL_injective,
      `Feit.HigherBSingletonEvenFieldNormR54.exists_norm,
      `Feit.HigherBSingletonEvenFieldNormR54.exists_original_torus_norm] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonEvenFieldNormR54
feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonEvenFieldNormR54.quadratic_mem_range
feit_report_type Feit.HigherBSingletonEvenFieldNormR54.quadratic_mem_range
#print Feit.HigherBSingletonEvenFieldNormR54.quadratic_mem_range

feit_report_type Feit.HigherBSingletonEvenFieldNormR54.quadraticEmbedding
#print Feit.HigherBSingletonEvenFieldNormR54.quadraticEmbedding

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonEvenFieldNormR54.quadraticEmbedding_apply
feit_report_type Feit.HigherBSingletonEvenFieldNormR54.quadraticEmbedding_apply
#print Feit.HigherBSingletonEvenFieldNormR54.quadraticEmbedding_apply

feit_report_type Feit.HigherBSingletonEvenFieldNormR54.torusSL
#print Feit.HigherBSingletonEvenFieldNormR54.torusSL

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonEvenFieldNormR54.torusSL_injective
feit_report_type Feit.HigherBSingletonEvenFieldNormR54.torusSL_injective
#print Feit.HigherBSingletonEvenFieldNormR54.torusSL_injective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonEvenFieldNormR54.exists_norm
feit_report_type Feit.HigherBSingletonEvenFieldNormR54.exists_norm
#print Feit.HigherBSingletonEvenFieldNormR54.exists_norm

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonEvenFieldNormR54.exists_original_torus_norm
feit_report_type Feit.HigherBSingletonEvenFieldNormR54.exists_original_torus_norm
#print Feit.HigherBSingletonEvenFieldNormR54.exists_original_torus_norm

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonEvenFieldNormR54.quadratic_mem_range,
      `Feit.HigherBSingletonEvenFieldNormR54.quadraticEmbedding,
      `Feit.HigherBSingletonEvenFieldNormR54.quadraticEmbedding_apply,
      `Feit.HigherBSingletonEvenFieldNormR54.torusSL,
      `Feit.HigherBSingletonEvenFieldNormR54.torusSL_injective,
      `Feit.HigherBSingletonEvenFieldNormR54.exists_norm,
      `Feit.HigherBSingletonEvenFieldNormR54.exists_original_torus_norm] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonEvenFieldNormR54] do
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

