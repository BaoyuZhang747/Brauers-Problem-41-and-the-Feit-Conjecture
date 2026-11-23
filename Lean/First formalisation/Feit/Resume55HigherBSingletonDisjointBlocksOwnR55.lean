import Feit.AxiomGate
import Feit.HigherBSingletonDisjointBlocksR55

/-! First new-only audit of the literal disjoint-support GL3/short-root block construction.
Actual mathematical parent pass is required before admission. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.HigherBSingletonDisjointBlocksR55.blockSize,
      `Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding,
      `Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_injective,
      `Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_det,
      `Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding,
      `Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding_injective,
      `Feit.HigherBSingletonDisjointBlocksR55.quadratic,
      `Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_preserves,
      `Feit.HigherBSingletonDisjointBlocksR55.short_map,
      `Feit.HigherBSingletonDisjointBlocksR55.shortRangeMap,
      `Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_map,
      `Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding_map] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.HigherBSingletonDisjointBlocksR55
feit_report_type Feit.HigherBSingletonDisjointBlocksR55.blockSize
#print Feit.HigherBSingletonDisjointBlocksR55.blockSize

feit_report_type Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding
#print Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_injective
feit_report_type Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_injective
#print Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_injective

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_det
feit_report_type Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_det
#print Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_det

feit_report_type Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding
#print Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding_injective
feit_report_type Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding_injective
#print Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding_injective

feit_report_type Feit.HigherBSingletonDisjointBlocksR55.quadratic
#print Feit.HigherBSingletonDisjointBlocksR55.quadratic

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_preserves
feit_report_type Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_preserves
#print Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_preserves

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDisjointBlocksR55.short_map
feit_report_type Feit.HigherBSingletonDisjointBlocksR55.short_map
#print Feit.HigherBSingletonDisjointBlocksR55.short_map

feit_report_type Feit.HigherBSingletonDisjointBlocksR55.shortRangeMap
#print Feit.HigherBSingletonDisjointBlocksR55.shortRangeMap

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_map
feit_report_type Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_map
#print Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_map

feit_assert_no_direct_conclusion_hypothesis Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding_map
feit_report_type Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding_map
#print Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding_map

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[`Feit.HigherBSingletonDisjointBlocksR55.blockSize,
      `Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding,
      `Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_injective,
      `Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_det,
      `Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding,
      `Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding_injective,
      `Feit.HigherBSingletonDisjointBlocksR55.quadratic,
      `Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_preserves,
      `Feit.HigherBSingletonDisjointBlocksR55.short_map,
      `Feit.HigherBSingletonDisjointBlocksR55.shortRangeMap,
      `Feit.HigherBSingletonDisjointBlocksR55.matrixEmbedding_map,
      `Feit.HigherBSingletonDisjointBlocksR55.specialEmbedding_map] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.HigherBSingletonDisjointBlocksR55] do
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

