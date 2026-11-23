import Feit.AxiomGate
import Feit.TrialityVaryingSourceTargetCertificatesR67

/-! Strict first own of the paired exact original varying source/target certificates.
The actual full outer telescope, stored contexts and target inclusion, point and restriction are reported.
Every stored declaration including local/generated values is mandatory. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
run_cmd do
  for declaration in #[`Feit.TrialityVaryingSourceTargetCertificatesR67.certificates] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar && !info.type.hasFVar && !value.hasFVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityVaryingSourceTargetCertificatesR67
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityVaryingSourceTargetCertificatesR67.certificates
feit_report_type Feit.TrialityVaryingSourceTargetCertificatesR67.certificates
#print Feit.TrialityVaryingSourceTargetCertificatesR67.certificates

-- Nonreducing outer telescope: proof-only inputs, actual let contexts and
-- final paired result are all retained. Counts are observed, never assumed from source.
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
          unless e.isAppOfArity ``And 2 do
            throwError "Expected the exact source/target conjunction"
          let source := e.getAppArgs[0]!
          let target := e.getAppArgs[1]!
          unless source.isAppOfArity ``And 2 do
            throwError "Expected source square and three further certificates"
          let square := source.getAppArgs[0]!
          let rest := source.getAppArgs[1]!
          unless square.isAppOfArity ``Eq 3 && rest.isAppOfArity ``And 2 do
            throwError "Source square or fixedness conjunction changed"
          let upper := rest.getAppArgs[0]!
          let rest := rest.getAppArgs[1]!
          unless rest.isAppOfArity ``And 2 do
            throwError "Expected lower fixedness and source normalization"
          let lower := rest.getAppArgs[0]!
          let sourceNorm := rest.getAppArgs[1]!
          let checkQuantified (label : String) (p : Expr) (normalization : Bool) : MetaM Unit := do
            match p with
            | .forallE n domain body bi =>
              withLocalDecl n bi domain fun x => do
                let result := body.instantiate1 x
                if normalization then
                  unless result.isAppOfArity ``Feit.HomogeneousQuotientTranslationsR8.Normalizes 7 do
                    throwError "Expected quantified normalization: {label}"
                  logInfo m!"FEIT_PAIR_NORMALIZES_PASS {label} domain={domain} inclusion={result.getAppArgs[4]!} point={result.getAppArgs[5]!} restriction={result.getAppArgs[6]!}"
                else
                  unless result.isAppOfArity ``Eq 3 do
                    throwError "Expected quantified fixed-point equality: {label}"
                  logInfo m!"FEIT_PAIR_FIXEDNESS_PASS {label} domain={domain} result={result}"
            | _ => throwError "Expected exactly one explicit quantified certificate: {label}"
          checkQuantified "upper" upper false
          checkQuantified "lower" lower false
          checkQuantified "source" sourceNorm true
          checkQuantified "target" target true
          logInfo m!"FEIT_PAIR_SQUARE_PASS {square}"
          logInfo m!"FEIT_PAIR_SOURCE {source}"
          logInfo m!"FEIT_PAIR_TARGET {target}"
          logInfo m!"FEIT_TELESCOPE_CONCLUSION {e}"
          return (0, 0)
    for declaration in #[`Feit.TrialityVaryingSourceTargetCertificatesR67.certificates] do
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
  let moduleName := `Feit.TrialityVaryingSourceTargetCertificatesR67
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
