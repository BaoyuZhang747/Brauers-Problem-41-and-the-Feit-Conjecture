import Feit.AxiomGate
import Feit.TrialityVaryingTargetNormalizationR67

/-! Strict first own of the exact original varying target-normalization certificate.
The actual full outer telescope, stored contexts and target inclusion, point and restriction are reported.
Every stored declaration including local/generated values is mandatory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.TrialityVaryingTargetNormalizationR67.target_normalizes] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityVaryingTargetNormalizationR67
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityVaryingTargetNormalizationR67.target_normalizes
feit_report_type Feit.TrialityVaryingTargetNormalizationR67.target_normalizes
#print Feit.TrialityVaryingTargetNormalizationR67.target_normalizes

-- Nonreducing outer telescope: proof-only inputs, actual let contexts and
-- final result are all retained. Counts are observed, never assumed from source.
run_cmd do
  liftTermElabM do
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Nat × Nat) := do
      match fuel with
      | 0 => throwError "Telescope traversal exceeded its 128-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_TELESCOPE_BINDER {n} : {t}"
            let counts ← visit fuel (body.instantiate1 x)
            return (counts.1 + 1, counts.2)
        | .letE n t value body nondep =>
          logInfo m!"FEIT_TELESCOPE_CONTEXT {n} : {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let counts ← visit fuel (body.instantiate1 x)
            return (counts.1, counts.2 + 1)
        | .mdata _ body => visit fuel body
        | _ =>
          unless e.isAppOfArity ``Feit.HomogeneousQuotientTranslationsR8.Normalizes 7 do
            throwError "Expected the actual terminal seven-argument normalization predicate"
          logInfo m!"FEIT_TARGET_NORMALIZES_PASS inclusion={e.getAppArgs[4]!} point={e.getAppArgs[5]!} restriction={e.getAppArgs[6]!}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {e}"
          return (0, 0)
    for declaration in #[`Feit.TrialityVaryingTargetNormalizationR67.target_normalizes] do
      let info ← getConstInfo declaration
      let expectedProp := true
      let actualProp ← isProp info.type
      unless actualProp == expectedProp do
        throwError "Selected declaration DATA/Prop mismatch: {declaration}"
      logInfo m!"FEIT_SELECTED_KIND {declaration} isProp={actualProp}"
      withOptions (fun options => options.setBool `pp.explicit false) do
        logInfo m!"FEIT_TELESCOPE_BEGIN {declaration}"
        let (binders, contexts) ← visit 128 info.type
        logInfo m!"FEIT_TELESCOPE_COUNTS {declaration} binders={binders} contexts={contexts}"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.TrialityVaryingTargetNormalizationR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing inventory module {moduleName}"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing inventory data {moduleName}"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar && !info.type.hasFVar do
      throwError "Module declaration type contains a placeholder: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing complete-inventory value {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Module declaration value contains a placeholder: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | .defnInfo _ => "definition"
      | _ => "type"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"
