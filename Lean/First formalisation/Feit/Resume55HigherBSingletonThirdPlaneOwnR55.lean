import Feit.AxiomGate
import Feit.HigherBSingletonThirdPlaneR55

/-! First new-only audit of the literal third-plane reflection and actual block spinor comparison.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.HigherBSingletonThirdPlaneR55.reflectionLinear,
      `Feit.HigherBSingletonThirdPlaneR55.reflectionGL,
      `Feit.HigherBSingletonThirdPlaneR55.reflectionGL_apply,
      `Feit.HigherBSingletonThirdPlaneR55.reflection_preserves,
      `Feit.HigherBSingletonThirdPlaneR55.reflection,
      `Feit.HigherBSingletonThirdPlaneR55.reflectionVector,
      `Feit.HigherBSingletonThirdPlaneR55.reflectionVector_norm,
      `Feit.HigherBSingletonThirdPlaneR55.reflection_formula,
      `Feit.HigherBSingletonThirdPlaneR55.block,
      `Feit.HigherBSingletonThirdPlaneR55.reflection_product_third,
      `Feit.HigherBSingletonThirdPlaneR55.third_spinor,
      `Feit.HigherBSingletonThirdPlaneR55.block_spinor] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonThirdPlaneR55
feit_report_type Feit.HigherBSingletonThirdPlaneR55.reflectionLinear
#print Feit.HigherBSingletonThirdPlaneR55.reflectionLinear

feit_report_type Feit.HigherBSingletonThirdPlaneR55.reflectionGL
#print Feit.HigherBSingletonThirdPlaneR55.reflectionGL

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonThirdPlaneR55.reflectionGL_apply
feit_report_type Feit.HigherBSingletonThirdPlaneR55.reflectionGL_apply
#print Feit.HigherBSingletonThirdPlaneR55.reflectionGL_apply

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonThirdPlaneR55.reflection_preserves
feit_report_type Feit.HigherBSingletonThirdPlaneR55.reflection_preserves
#print Feit.HigherBSingletonThirdPlaneR55.reflection_preserves

feit_report_type Feit.HigherBSingletonThirdPlaneR55.reflection
#print Feit.HigherBSingletonThirdPlaneR55.reflection

feit_report_type Feit.HigherBSingletonThirdPlaneR55.reflectionVector
#print Feit.HigherBSingletonThirdPlaneR55.reflectionVector

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonThirdPlaneR55.reflectionVector_norm
feit_report_type Feit.HigherBSingletonThirdPlaneR55.reflectionVector_norm
#print Feit.HigherBSingletonThirdPlaneR55.reflectionVector_norm

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonThirdPlaneR55.reflection_formula
feit_report_type Feit.HigherBSingletonThirdPlaneR55.reflection_formula
#print Feit.HigherBSingletonThirdPlaneR55.reflection_formula

feit_report_type Feit.HigherBSingletonThirdPlaneR55.block
#print Feit.HigherBSingletonThirdPlaneR55.block

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonThirdPlaneR55.reflection_product_third
feit_report_type Feit.HigherBSingletonThirdPlaneR55.reflection_product_third
#print Feit.HigherBSingletonThirdPlaneR55.reflection_product_third

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonThirdPlaneR55.third_spinor
feit_report_type Feit.HigherBSingletonThirdPlaneR55.third_spinor
#print Feit.HigherBSingletonThirdPlaneR55.third_spinor

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonThirdPlaneR55.block_spinor
feit_report_type Feit.HigherBSingletonThirdPlaneR55.block_spinor
#print Feit.HigherBSingletonThirdPlaneR55.block_spinor

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.HigherBSingletonThirdPlaneR55.reflectionLinear,
      `Feit.HigherBSingletonThirdPlaneR55.reflectionGL,
      `Feit.HigherBSingletonThirdPlaneR55.reflectionGL_apply,
      `Feit.HigherBSingletonThirdPlaneR55.reflection_preserves,
      `Feit.HigherBSingletonThirdPlaneR55.reflection,
      `Feit.HigherBSingletonThirdPlaneR55.reflectionVector,
      `Feit.HigherBSingletonThirdPlaneR55.reflectionVector_norm,
      `Feit.HigherBSingletonThirdPlaneR55.reflection_formula,
      `Feit.HigherBSingletonThirdPlaneR55.block,
      `Feit.HigherBSingletonThirdPlaneR55.reflection_product_third,
      `Feit.HigherBSingletonThirdPlaneR55.third_spinor,
      `Feit.HigherBSingletonThirdPlaneR55.block_spinor] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonThirdPlaneR55] do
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

