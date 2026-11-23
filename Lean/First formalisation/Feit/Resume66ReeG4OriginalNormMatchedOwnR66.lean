import Feit.AxiomGate
import Feit.ReeG4OriginalNormMatchedR66

/-! Focused first-own of the original SAME-character norm-selected Ree conclusion.
One theorem with strict selected and unfiltered stored-expression checks.
The literal outer telescope retains one chosen R36 witness and all dependent
original data. Normalization, selected stability and matched outcomes must not
be supplied; instSelectedMono is an ordinary retained class-typed let. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.ReeG4OriginalNormMatchedR66.exists_original_relation] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.ReeG4OriginalNormMatchedR66
feit_assert_no_direct_conclusion_hypothesis Feit.ReeG4OriginalNormMatchedR66.exists_original_relation
feit_report_type Feit.ReeG4OriginalNormMatchedR66.exists_original_relation
#print Feit.ReeG4OriginalNormMatchedR66.exists_original_relation

/-! Structural stored-expression display adapted from the passed OrdinaryConclusion
audit. No whnf, delta reduction, new mathematical declaration or proof replay.
Every outer forall domain and let value is displayed; required original/cited
names are checked exactly once. All 85 constructed contexts must be literal lets.
Named removed inputs, literal Normalization/RawOriginalData/matched-result inputs
are rejected. The actual chosen witness and data-provider heads are retained.
No general hidden-outcome or continuation equivalence test is claimed. -/
run_cmd do
  liftTermElabM do
    let target := `Feit.ReeG4OriginalNormMatchedR66.exists_original_relation
    let info ← getConstInfo target
    let requiredContexts : Array Name := #[`phi0, `hQuotientPositive, `sigma0, `hRoot, `hDomain0, `W, `b, `hNorm, `sigmaPrime, `psiL, `D, `E, `instSelectedUpper, `instSelectedLower, `i, `hF, `instSelectedMono, `hGeometry, `hPowerD, `hPowerL, `hGeometryFacts, `wordLength, `hWord, `hpower, `hpowerL, `h, `hf, `correctionPoint, `hSelected, `hLevi, `hLang, `hCorrectedLevi, `a, `hfa, `hInner, `hSeriesConj, `sigmaBase, `hSigmaCommute, `hSigmaDomain, `phi, `hPresentation, `hSelectedScheme, `hActor, `hL, `reePsi, `reeL, `reeN, `reeH, `hReeLeviSquare, `reeLeviInclusion, `reeB0, `reeB1, `reePrimal, `hReeUpperPower, `hReeLowerPowerScheme, `reeFactorUpper, `reeFactorLower, `reeRangeLower, `reeOriginalLower, `reeUpperCoordinates, `reeLowerCoordinates, `reeStarPoint, `reeDualLevi, `hReeStarInjective, `reeTD, `reeDualAmbient, `reeFD, `hReeTD_F, `hReeLeviCoordinates, `hReeParameterInLevi, `reeT0, `hReeT0Fixed, `reeFactorCoordinates, `reePiL, `hReeSPointValue, `hReeSPointFixed, `reeSFactor, `hReeDualReturn, `reeFactorCast, `reeCycleFixed, `reeStarTo, `reePiStar, `dict, `reeSeries, `reeInduction]
    let requiredInputs : Array Name := #[`gamma, `r, `m, `d, `hm, `hd, `hmr, `hdm, `hReturn, `hDomain, `A0, `hCard, `hBrauer, `D0, `F, `hQuotient, `E0, `chi, `P, `hProduct, `hBackground, `hDescent, `hOrbit, `hSource, `C, `ell, `hSupport, `hIso, `hOrdinary, `hInt, `Aconst, `Avary, `hProdReductive, `hConstParabolic, `hVaryParabolic, `hProdLevi, `hConstComplete, `hVaryComplete, `hConstRadical, `hVaryRadical, `hProdPositive, `Vconst, `jconst, `hjconst, `qImage, `hImageSquare, `hImageInjective, `GstarScheme, `LstarScheme, `iLstar, `psiGstar, `FStar, `psiLstar, `FLstar, `hRestrictStar, `hFstar, `hDualPowerG, `hDualPower, `sOriginal, `hOriginalCentralizer, `B0star, `B1star, `dualCommon, `eStarG, `eStar, `hStarG, `hStar, `hStarInclusion, `hPsiGeometric, `hOriginalPrimeToTwo, `hCentralizerCriterion, `unitCoordinates, `rootsID, `Tbase, `TbaseStar, `iTbase, `iTbaseStar, `RootIndex, `DualRootIndex, `hPrimalLeviReductive, `hDualLeviReductive, `hPrimalBaseTorus, `hDualBaseTorus, `sigmaT, `sigmaTstar, `hStableT, `hStableTstar, `actualRoots, `hFrobeniusTranspose, `hFirstParabolics, `hSecondParabolics, `hCommonLevi, `productTori, `Tfactor, `TfactorStar, `iFactor, `iFactorStar, `factorDelta, `factorTori, `originalSeries, `hOriginalSeries, `hTaylor88, `hNormalComparisonDomain, `hNatDimension0, `hNatDimension1, `sign, `fieldExponent, `hFieldPositive, `hT, `hS, `hSigned, `hSeries, `hCovariance, `hGalois, `tau0, `hDomainH, `hLangStatement, `y0, `hTau, `Pnorm, `hWordNorm, `hInnerNorm]
    let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
      match fuel with
      | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if #[`hRadical, `rawData, `hRawData, `hRaw, `rawOriginalData,
              `hMatched, `matchedData, `hMatchedData, `f, `hFieldRecognition,
              `hPhi, `hWordLength, `Normalization, `normalization,
              `hNormalization, `hStability, `hRangeStable].contains n || requiredContexts.contains n then
            throwError "Unexpected supplied normalization/constructed/target outcome binder: {n}"
          if t.getAppFn'.isConstOf ``Feit.ReeOriginalNormSelectedConstructionR63.Normalization then
            throwError "Unexpected literal Normalization input: {n}"
          if t.getAppFn'.isConstOf ``Feit.ExceptionalProperLeviOriginalConclusionR34.RawOriginalData then
            throwError "Unexpected literal RawOriginalData premise in the final original theorem: {n}"
          if t.getAppFn'.isConstOf ``Feit.CyclotomicMatchedPairRealization then
            throwError "Unexpected literal matched-realization premise: {n}"
          if t.getAppFn'.isConstOf ``Nonempty then
            if let some body := t.getAppArgs[0]? then
              if body.getAppFn'.isConstOf ``Feit.CyclotomicMatchedPairRealization then
                throwError "Unexpected literal Nonempty matched-realization premise: {n}"
              if body.getAppFn'.isConstOf ``Feit.ReeOriginalNormSelectedConstructionR63.Normalization then
                throwError "Unexpected literal Nonempty Normalization input: {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_INPUT_BINDER {n}: {t}"
            if requiredInputs.contains n then
              logInfo m!"FEIT_STORED_CITED_INPUT {n}: {t}"
            let result ← visit fuel (body.instantiate1 x)
            return (result.1, result.2.push n)
        | .letE n t value body nondep =>
          logInfo m!"FEIT_STORED_INPUT_CONTEXT {n}: {t} := {value}"
          let expectedHead : Option Name :=
            if n == `W then some ``Feit.ReeOriginalNormSelectedConstructionR63.chosenNormalization
            else if n == `D then some ``Feit.ReeOriginalNormSelectedConstructionR63.selectedData
            else if n == `E then some ``Feit.ReeOriginalNormSelectedConstructionR63.selectedParabolic
            else if n == `hGeometry then some ``Feit.ReeOriginalNormSelectedConstructionR63.selected_geometry
            else if n == `instSelectedMono then some ``Feit.ReeOriginalNormSelectedConstructionR63.originalInclusion_mono
            else none
          if let some expected := expectedHead then
            unless value.getAppFn'.isConstOf expected do
              throwError "Constructed context {n} lost its original provider {expected}"
            logInfo m!"FEIT_STORED_ORIGINAL_PROVIDER {n}: {expected}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let result ← visit fuel (body.instantiate1 x)
            return (result.1.push n, result.2)
        | .mdata _ body => visit fuel body
        | _ =>
          logInfo m!"FEIT_STORED_INPUT_CONCLUSION {target}: {e}"
          unless e.getAppFn'.isConstOf ``Nonempty do
            throwError "Expected the original Nonempty matched-realization conclusion"
          let some resultType := e.getAppArgs[0]?
            | throwError "Missing Nonempty result carrier"
          unless resultType.getAppFn'.isConstOf ``Feit.CyclotomicMatchedPairRealization do
            throwError "Expected the original CyclotomicMatchedPairRealization carrier"
          logInfo m!"FEIT_STORED_ORIGINAL_MATCHED_RESULT {target}: Nonempty CyclotomicMatchedPairRealization"
          return (#[], #[])
    let (foundContexts, foundInputs) ← visit 256 info.type
    for n in requiredContexts do
      unless (foundContexts.filter (· == n)).size == 1 do
        throwError "Expected exactly one literal original context let {n}"
    unless foundContexts.size == requiredContexts.size do
      throwError "Unexpected extra or missing literal norm-selected context"
    for n in requiredInputs do
      unless (foundInputs.filter (· == n)).size == 1 do
        throwError "Expected exactly one cited/model premise binder {n}"
    logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all 85 required contexts and 122 original/cited inputs present exactly once; one R36 witness and source A0/hCard retained, selected data/stability constructed"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.ReeG4OriginalNormMatchedR66] do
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

