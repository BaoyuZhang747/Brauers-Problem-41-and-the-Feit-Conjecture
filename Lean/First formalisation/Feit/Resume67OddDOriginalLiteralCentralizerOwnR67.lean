import Feit.AxiomGate
import Feit.OddDOriginalLiteralCentralizerR67

/-! Strict first own: nine literal centralizer exports, all stored module values.
Expected names below are source-derived. Counts and construction-let retention
are observed from the actual nonreducing telescope, never inferred as a pass.
-/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for (declaration, expectedProp) in #[
      (`Feit.OddDOriginalLiteralCentralizerR67.centralizer, false),
      (`Feit.OddDOriginalLiteralCentralizerR67.centralizer_iff, true),
      (`Feit.OddDOriginalLiteralCentralizerR67.centralizer_F_stable, true),
      (`Feit.OddDOriginalLiteralCentralizerR67.frobenius, false),
      (`Feit.OddDOriginalLiteralCentralizerR67.finiteInclusion, false),
      (`Feit.OddDOriginalLiteralCentralizerR67.phi, false),
      (`Feit.OddDOriginalLiteralCentralizerR67.torus_mem, true),
      (`Feit.OddDOriginalLiteralCentralizerR67.inclusion_facts, true),
      (`Feit.OddDOriginalLiteralCentralizerR67.matrix_input, true)] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let axioms ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected expression contains a placeholder {declaration}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {axioms}"
    liftTermElabM do
      let actualProp ← isProp info.type
      unless actualProp == expectedProp do
        throwError "Selected DATA/Prop kind mismatch {declaration}"
      logInfo m!"FEIT_SELECTED_KIND {declaration} isProp={actualProp}"

feit_assert_module_axioms Feit.OddDOriginalLiteralCentralizerR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralCentralizerR67.centralizer_iff
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralCentralizerR67.centralizer_F_stable
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralCentralizerR67.torus_mem
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralCentralizerR67.inclusion_facts
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalLiteralCentralizerR67.matrix_input

feit_report_type Feit.OddDOriginalLiteralCentralizerR67.centralizer
feit_report_type Feit.OddDOriginalLiteralCentralizerR67.centralizer_iff
feit_report_type Feit.OddDOriginalLiteralCentralizerR67.centralizer_F_stable
feit_report_type Feit.OddDOriginalLiteralCentralizerR67.frobenius
feit_report_type Feit.OddDOriginalLiteralCentralizerR67.finiteInclusion
feit_report_type Feit.OddDOriginalLiteralCentralizerR67.phi
feit_report_type Feit.OddDOriginalLiteralCentralizerR67.torus_mem
feit_report_type Feit.OddDOriginalLiteralCentralizerR67.inclusion_facts
feit_report_type Feit.OddDOriginalLiteralCentralizerR67.matrix_input
#print Feit.OddDOriginalLiteralCentralizerR67.centralizer
#print Feit.OddDOriginalLiteralCentralizerR67.centralizer_iff
#print Feit.OddDOriginalLiteralCentralizerR67.centralizer_F_stable
#print Feit.OddDOriginalLiteralCentralizerR67.frobenius
#print Feit.OddDOriginalLiteralCentralizerR67.finiteInclusion
#print Feit.OddDOriginalLiteralCentralizerR67.phi
#print Feit.OddDOriginalLiteralCentralizerR67.torus_mem
#print Feit.OddDOriginalLiteralCentralizerR67.inclusion_facts
#print Feit.OddDOriginalLiteralCentralizerR67.matrix_input

run_cmd do
  liftTermElabM do
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Nat × Nat × Array Name) := do
      match fuel with
      | 0 => throwError "Literal centralizer telescope exceeded 128 nodes"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_TELESCOPE_BINDER {n} : {t}"
            let (binders, contexts, names) ← visit fuel (body.instantiate1 x)
            return (binders + 1, contexts, names.push n)
        | .letE n t value body nondep =>
          logInfo m!"FEIT_TELESCOPE_CONTEXT {n} : {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let (binders, contexts, names) ← visit fuel (body.instantiate1 x)
            return (binders, contexts + 1, names.push n)
        | .mdata _ body => visit fuel body
        | _ =>
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {e}"
          return (0, 0, #[])
    let baseNames : Array Name := #[`j, `lengths, `piK, `Xmatrix, `gamma]
    let frobeniusNames : Array Name := #[`FH, `FT, `hf, `hcoverF, `hgammaF]
    let selections : Array (Name × Array Name) := #[
      (`Feit.OddDOriginalLiteralCentralizerR67.centralizer, baseNames),
      (`Feit.OddDOriginalLiteralCentralizerR67.centralizer_iff,
        baseNames ++ #[`hcenterScalar, `h, `t]),
      (`Feit.OddDOriginalLiteralCentralizerR67.centralizer_F_stable,
        baseNames ++ frobeniusNames ++ #[`a, `ha]),
      (`Feit.OddDOriginalLiteralCentralizerR67.frobenius, baseNames ++ frobeniusNames),
      (`Feit.OddDOriginalLiteralCentralizerR67.finiteInclusion, baseNames ++ frobeniusNames),
      (`Feit.OddDOriginalLiteralCentralizerR67.phi, baseNames ++ frobeniusNames ++ #[`model]),
      (`Feit.OddDOriginalLiteralCentralizerR67.torus_mem, baseNames ++ #[`t]),
      (`Feit.OddDOriginalLiteralCentralizerR67.inclusion_facts,
        baseNames ++ frobeniusNames ++ #[`model]),
      (`Feit.OddDOriginalLiteralCentralizerR67.matrix_input, baseNames ++ #[`hcenterScalar])]
    for (declaration, required) in selections do
      let info ← getConstInfo declaration
      logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
      let (binders, contexts, names) ← visit 128 info.type
      for n in required do
        unless names.contains n do
          throwError "Required original input missing {declaration}: {n}"
      for n in #[`C, `FC, `iC, `hiC, `hphi, `hcovC, `hmodelC, `hTorusRange, `hcentral] do
        if names.contains n then
          throwError "Unexpected arbitrary outcome binder {declaration}: {n}"
      logInfo m!"FEIT_REQUIRED_NAMES_PASS {declaration} required={required.size}"
      logInfo m!"FEIT_TELESCOPE_COUNTS {declaration} binders={binders} contexts={contexts}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalLiteralCentralizerR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar do
      throwError "Module declaration type contains a placeholder {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing complete-inventory value {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar do
      throwError "Module declaration value contains a placeholder {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
