import Feit.AxiomGate
import Feit.OddDOriginalOrthogonalOddChainsR58

/-! First new-only audit of the actual odd-chain orthogonal producer.
All fourteen values have strict checks, types, bodies and individual telescopes;
all seven theorem declarations have controls. Every stored private/generated
expression is inspected; data definitions have no theorem control. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[
      `Feit.OddDOriginalOrthogonalOddChainsR58.ChainMatrix,
      `Feit.OddDOriginalOrthogonalOddChainsR58.coefficient,
      `Feit.OddDOriginalOrthogonalOddChainsR58.gram,
      `Feit.OddDOriginalOrthogonalOddChainsR58.gram_symmetric,
      `Feit.OddDOriginalOrthogonalOddChainsR58.gram_invertible,
      `Feit.OddDOriginalOrthogonalOddChainsR58.formAdjoint,
      `Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal,
      `Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal_iff_gram,
      `Feit.OddDOriginalOrthogonalOddChainsR58.positiveOrthogonal,
      `Feit.OddDOriginalOrthogonalOddChainsR58.positive_shift_skew,
      `Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint,
      `Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_val,
      `Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_ne_one,
      `Feit.OddDOriginalOrthogonalOddChainsR58.positiveOrthogonal_isPGroup] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.OddDOriginalOrthogonalOddChainsR58
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalOddChainsR58.gram_symmetric
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalOddChainsR58.gram_invertible
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal_iff_gram
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalOddChainsR58.positive_shift_skew
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_val
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_ne_one
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalOrthogonalOddChainsR58.positiveOrthogonal_isPGroup
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.ChainMatrix
#print Feit.OddDOriginalOrthogonalOddChainsR58.ChainMatrix
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.coefficient
#print Feit.OddDOriginalOrthogonalOddChainsR58.coefficient
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.gram
#print Feit.OddDOriginalOrthogonalOddChainsR58.gram
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.gram_symmetric
#print Feit.OddDOriginalOrthogonalOddChainsR58.gram_symmetric
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.gram_invertible
#print Feit.OddDOriginalOrthogonalOddChainsR58.gram_invertible
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.formAdjoint
#print Feit.OddDOriginalOrthogonalOddChainsR58.formAdjoint
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal
#print Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal_iff_gram
#print Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal_iff_gram
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.positiveOrthogonal
#print Feit.OddDOriginalOrthogonalOddChainsR58.positiveOrthogonal
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.positive_shift_skew
#print Feit.OddDOriginalOrthogonalOddChainsR58.positive_shift_skew
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint
#print Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_val
#print Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_val
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_ne_one
#print Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_ne_one
feit_report_type Feit.OddDOriginalOrthogonalOddChainsR58.positiveOrthogonal_isPGroup
#print Feit.OddDOriginalOrthogonalOddChainsR58.positiveOrthogonal_isPGroup

-- Individual telescope fields keep the final conclusion visible even when
-- the ordinary whole-type printer abbreviates a long dependent telescope.
run_cmd do
  liftTermElabM do
    for declaration in #[
      `Feit.OddDOriginalOrthogonalOddChainsR58.ChainMatrix,
      `Feit.OddDOriginalOrthogonalOddChainsR58.coefficient,
      `Feit.OddDOriginalOrthogonalOddChainsR58.gram,
      `Feit.OddDOriginalOrthogonalOddChainsR58.gram_symmetric,
      `Feit.OddDOriginalOrthogonalOddChainsR58.gram_invertible,
      `Feit.OddDOriginalOrthogonalOddChainsR58.formAdjoint,
      `Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal,
      `Feit.OddDOriginalOrthogonalOddChainsR58.orthogonal_iff_gram,
      `Feit.OddDOriginalOrthogonalOddChainsR58.positiveOrthogonal,
      `Feit.OddDOriginalOrthogonalOddChainsR58.positive_shift_skew,
      `Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint,
      `Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_val,
      `Feit.OddDOriginalOrthogonalOddChainsR58.cayleyPoint_ne_one,
      `Feit.OddDOriginalOrthogonalOddChainsR58.positiveOrthogonal_isPGroup] do
      let info ← getConstInfo declaration
      forallTelescope info.type fun hypotheses conclusion => do
        withOptions (fun options => options.setBool `pp.explicit false) do
          for hypothesis in hypotheses do
            let hypothesisType ← inferType hypothesis
            logInfo m!"FEIT_TELESCOPE_BINDER {hypothesis} : {hypothesisType}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {conclusion}"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.OddDOriginalOrthogonalOddChainsR58] do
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

