import Feit.AxiomGate
import Feit.ReeG4OriginalMatchedConclusionR63

/-! Focused first-own of the original SAME-parameter Ree matched conclusion.
One theorem with strict selected and unfiltered stored-expression checks.
The literal outer forall/let telescope exposes original contexts and cited inputs
without reduction; raw radical data must be derived internally. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.ReeG4OriginalMatchedConclusionR63.exists_original_relation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeG4OriginalMatchedConclusionR63
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG4OriginalMatchedConclusionR63.exists_original_relation
feit_report_type Feit.ReeG4OriginalMatchedConclusionR63.exists_original_relation
#print Feit.ReeG4OriginalMatchedConclusionR63.exists_original_relation

/-! Structural stored-expression display adapted from the passed OrdinaryConclusion
audit. No whnf, delta reduction, new mathematical declaration or proof replay.
Every outer forall domain and let value is displayed; required original/cited
names are checked exactly once. Named raw-data premises and literal
RawOriginalData-headed domains are rejected, alongside hRadical. The separate
direct-conclusion guard remains unchanged; no general equivalence test is claimed. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.ReeG4OriginalMatchedConclusionR63.exists_original_relation
    let info ← getConstInfo target
    let requiredContexts : Array Name := #[`reePsi, `reeL, `reeN, `reeH, `hReeLeviSquare, `reeLeviInclusion, `reeB0, `reeB1, `reePrimal, `hReeUpperPower, `hReeLowerPowerScheme, `reeFactorUpper, `reeFactorLower, `reeRangeLower, `reeOriginalLower, `reeUpperCoordinates, `reeLowerCoordinates, `reeStarPoint, `reeDualLevi, `hReeStarInjective, `reeTD, `reeDualAmbient, `reeFD, `hReeTD_F, `hReeLeviCoordinates, `hReeParameterInLevi, `reeT0, `hReeT0Fixed, `reeFactorCoordinates, `reePiL, `hReeSPointValue, `hReeSPointFixed, `reeSFactor, `hReeDualReturn, `reeFactorCast, `reeCycleFixed, `reeStarTo, `reePiStar, `dict, `reeSeries, `reeInduction]
    let requiredInputs : Array Name := #[`f, `hFieldRecognition, `hBrauer, `D, `F, `hQuotient, `E, `i, `hF, `h, `hf, `wordLength, `hpower, `phi, `chi, `hL, `P, `hProduct, `hLevi, `hBackground, `hDescent, `hOrbit, `hSource, `C, `ell, `hSupport, `hIso, `hOrdinary, `hInt, `sigmaBase, `hSigmaCommute, `hSigmaDomain, `hPhi, `hSelectedScheme, `hWordLength, `correctionPoint, `psiL, `hLang, `hCorrectedLevi, `hpowerL, `Aconst, `Avary, `hProdReductive, `hConstParabolic, `hVaryParabolic, `hProdLevi, `hConstComplete, `hVaryComplete, `hConstRadical, `hVaryRadical, `hProdPositive, `Vconst, `jconst, `hjconst, `qImage, `hImageSquare, `hImageInjective, `GstarScheme, `LstarScheme, `iLstar, `psiGstar, `FStar, `psiLstar, `FLstar, `hRestrictStar, `hFstar, `hDualPowerG, `hDualPower, `sOriginal, `hOriginalCentralizer, `B0star, `B1star, `dualCommon, `eStarG, `eStar, `hStarG, `hStar, `hStarInclusion, `hPsiGeometric, `hOriginalPrimeToTwo, `hCentralizerCriterion, `unitCoordinates, `rootsID, `Tbase, `TbaseStar, `iTbase, `iTbaseStar, `RootIndex, `DualRootIndex, `hPrimalLeviReductive, `hDualLeviReductive, `hPrimalBaseTorus, `hDualBaseTorus, `sigmaT, `sigmaTstar, `hStableT, `hStableTstar, `actualRoots, `hFrobeniusTranspose, `hFirstParabolics, `hSecondParabolics, `hCommonLevi, `productTori, `Tfactor, `TfactorStar, `iFactor, `iFactorStar, `factorDelta, `factorTori, `originalSeries, `hOriginalSeries, `hTaylor88, `hNormalComparisonDomain, `hNatDimension0, `hNatDimension1, `sign, `fieldExponent, `hFieldPositive, `hT, `hS, `hSigned, `hSeries, `hCovariance, `hGalois]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`hRadical, `rawData, `hRawData, `hRaw].contains n then
            throwError "Unexpected supplied raw-data or hRadical binder in the final original theorem: {n}"
          if t.getAppFn'.isConstOf ``Feit.ExceptionalProperLeviOriginalConclusionR34.RawOriginalData then
            throwError "Unexpected literal RawOriginalData premise in the final original theorem: {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            if requiredInputs.contains n then
              logInfo m!"FEIT_STORED_CITED_INPUT {n}: {t}"
            let result ← visit fuel (body.instantiate1 x)
            return (result.1, result.2.push n)
        | .letE n t value body nondep =>
          logInfo m!"FEIT_STORED_INPUT_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let result ← visit fuel (body.instantiate1 x)
            return (result.1.push n, result.2)
        | .mdata _ body => visit fuel body
        | _ =>
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          return (#[], #[])
    let (foundContexts, foundInputs) ← visit 256 info.type
    for n in requiredContexts do
      unless (foundContexts.filter (· == n)).size == 1 do
        throwError "Expected exactly one literal original context let {n}"
    for n in requiredInputs do
      unless (foundInputs.filter (· == n)).size == 1 do
        throwError "Expected exactly one cited/model premise binder {n}"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all 41 required contexts and 124 original/cited inputs present exactly once; no named supplied raw-data/hRadical or literal RawOriginalData domain"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ReeG4OriginalMatchedConclusionR63] do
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

