import Feit.AxiomGate
import Feit.HigherBSingletonShortRootR54

/-! First new-only audit of the literal singleton short-root coordinate construction.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.HigherBSingletonShortRootR54.shortMatrix,
      `Feit.HigherBSingletonShortRootR54.shortHom,
      `Feit.HigherBSingletonShortRootR54.quadratic,
      `Feit.HigherBSingletonShortRootR54.short_preserves,
      `Feit.HigherBSingletonShortRootR54.short_injective,
      `Feit.HigherBSingletonShortRootR54.short_one_order,
      `Feit.HigherBSingletonShortRootR54.short_one_map,
      `Feit.HigherBSingletonShortRootR54.original_root_order,
      `Feit.HigherBSingletonShortRootR54.original_root_spinor] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonShortRootR54
feit_report_type Feit.HigherBSingletonShortRootR54.shortMatrix
#print Feit.HigherBSingletonShortRootR54.shortMatrix

feit_report_type Feit.HigherBSingletonShortRootR54.shortHom
#print Feit.HigherBSingletonShortRootR54.shortHom

feit_report_type Feit.HigherBSingletonShortRootR54.quadratic
#print Feit.HigherBSingletonShortRootR54.quadratic

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonShortRootR54.short_preserves
feit_report_type Feit.HigherBSingletonShortRootR54.short_preserves
#print Feit.HigherBSingletonShortRootR54.short_preserves

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonShortRootR54.short_injective
feit_report_type Feit.HigherBSingletonShortRootR54.short_injective
#print Feit.HigherBSingletonShortRootR54.short_injective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonShortRootR54.short_one_order
feit_report_type Feit.HigherBSingletonShortRootR54.short_one_order
#print Feit.HigherBSingletonShortRootR54.short_one_order

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonShortRootR54.short_one_map
feit_report_type Feit.HigherBSingletonShortRootR54.short_one_map
#print Feit.HigherBSingletonShortRootR54.short_one_map

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonShortRootR54.original_root_order
feit_report_type Feit.HigherBSingletonShortRootR54.original_root_order
#print Feit.HigherBSingletonShortRootR54.original_root_order

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonShortRootR54.original_root_spinor
feit_report_type Feit.HigherBSingletonShortRootR54.original_root_spinor
#print Feit.HigherBSingletonShortRootR54.original_root_spinor

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.HigherBSingletonShortRootR54.shortMatrix,
      `Feit.HigherBSingletonShortRootR54.shortHom,
      `Feit.HigherBSingletonShortRootR54.quadratic,
      `Feit.HigherBSingletonShortRootR54.short_preserves,
      `Feit.HigherBSingletonShortRootR54.short_injective,
      `Feit.HigherBSingletonShortRootR54.short_one_order,
      `Feit.HigherBSingletonShortRootR54.short_one_map,
      `Feit.HigherBSingletonShortRootR54.original_root_order,
      `Feit.HigherBSingletonShortRootR54.original_root_spinor] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonShortRootR54] do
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

