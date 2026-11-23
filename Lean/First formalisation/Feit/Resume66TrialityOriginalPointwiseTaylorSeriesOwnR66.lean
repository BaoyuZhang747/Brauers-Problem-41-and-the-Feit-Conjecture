import Feit.AxiomGate
import Feit.TrialityOriginalPointwiseTaylorSeriesR66

/-! Fresh strict audit of the original pointwise Taylor-series attachment.
Three public declarations; every stored domain/context/result is displayed.
The same-parameter constructor and actual label API must occur in stored proof.
All private/generated/instance values remain mandatory, without filtering. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  for declaration in #[`Feit.TrialityOriginalPointwiseTaylorSeriesR66.firstProjection, `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection, `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_pointwise_series] do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing selected value {declaration}"
    let dependencies ← Lean.collectAxioms declaration
    logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar}"
    logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry && !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar do
      throwError "Selected serialized expression contains a placeholder: {declaration}"

feit_assert_module_axioms Feit.TrialityOriginalPointwiseTaylorSeriesR66
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPointwiseTaylorSeriesR66.firstProjection
feit_report_type Feit.TrialityOriginalPointwiseTaylorSeriesR66.firstProjection
#print Feit.TrialityOriginalPointwiseTaylorSeriesR66.firstProjection
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection
feit_report_type Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection
#print Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection
feit_assert_no_direct_conclusion_hypothesis Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_pointwise_series
feit_report_type Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_pointwise_series
#print Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_pointwise_series

/-! Structural stored-expression display adapted from the passed OrdinaryConclusion
audit. No whnf, delta reduction, new mathematical declaration or proof replay.
Every outer forall domain, any literal let value, and terminal result is displayed.
Each selection must retain its exact prescribed structural/published inputs once. -/
run_cmd do
  liftTermElabM do
    for target in #[`Feit.TrialityOriginalPointwiseTaylorSeriesR66.firstProjection, `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection, `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_pointwise_series] do
      let info ← getConstInfo target
      let requiredContexts : Array Name :=
        if target == `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_pointwise_series then #[`s] else #[]
      let requiredInputs : Array Name :=
        if target == `Feit.TrialityOriginalPointwiseTaylorSeriesR66.firstProjection then
          #[`K, `k, `B0star, `m, `hmPositive, `LdualScheme, `psiLstar, `FLstar, `hDualPower, `eStar, `hStar]
        else if target == `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection then
          #[`K, `k, `TD, `B0star, `m, `hmPositive, `LdualScheme, `psiLstar, `FLstar, `hDualPower, `dualLevi, `FD, `eTD, `hTD_F, `eStar, `hStar, `t0, `hFt]
        else
          #[`K, `k, `S, `TD, `B0, `B1, `B0star, `B1star, `L, `FL, `psi, `H, `E, `u, `huH, `eLower, `eL0, `m, `hmPositive, `LdualScheme, `psiLstar, `FLstar, `hDualPower, `dualLevi, `FD, `eTD, `hTD_F, `eStar, `hStar, `p, `hp, `Published, `unitCoordinates, `rootsID, `Tbase, `TbaseStar, `iTbase, `iTbaseStar, `RootIndex, `DualRootIndex, `Tfactor, `TfactorStar, `iFactor, `iFactorStar, `factorDelta, `factorTori, `dict, `primal, `hDictPrimal, `series, `hOriginalSeries, `hTaylor88, `semisimple, `hSemisimpleOrder, `GdualScheme, `iLstar, `psiGstar, `hDualRestrict, `hPsiGeometric, `eAmbient, `hLeviCoordinates, `eG, `hDualLeviSquare, `hCentralizerCriterion, `t0, `ht, `hFt, `connected, `hconnected, `hLevi, `beta, `hbeta]
      let expectedForalls : Nat :=
        if target == `Feit.TrialityOriginalPointwiseTaylorSeriesR66.firstProjection then 15
        else if target == `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection then 23
        else 88
      let rec visit (fuel : Nat) (e : Expr) : MetaM (Array Name × Array Name) := do
        match fuel with
        | 0 => throwError "Stored original-input traversal exceeded its 256-node bound"
        | fuel + 1 =>
          match e with
          | .forallE n t body bi =>
            if #[`s, `dualParameter, `parameterData, `hFirstParameter, `hParameter,
                `hBeta0, `hThetaProjected, `hProduct, `hRadical, `hMatched,
                `hProductSeries].contains n then
              throwError "Unexpected supplied constructed parameter/target outcome: {n}"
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
      unless foundInputs.size == expectedForalls do
        throwError "Unexpected complete forall count for {target}: {foundInputs.size}, expected {expectedForalls}"
      unless foundContexts.size == requiredContexts.size do
        throwError "Unexpected complete literal context count for {target}: {foundContexts.size}"
      for n in requiredContexts do
        unless (foundContexts.filter (· == n)).size == 1 do
          throwError "Expected exactly one literal original context let {n}"
      for n in requiredInputs do
        unless (foundInputs.filter (· == n)).size == 1 do
          throwError "Expected exactly one required pointwise Taylor input binder {n}"
      logInfo m!"FEIT_STORED_INPUT_CONTEXT_PASS {target}: {foundContexts.size} context lets; {foundInputs.size} forall binders; all {requiredInputs.size} required pointwise Taylor inputs present exactly once"

run_cmd do
  let environment ← getEnv
  for moduleName in #[`Feit.TrialityOriginalPointwiseTaylorSeriesR66] do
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


/-! These are raw constant-occurrence checks, not reduction or proof replay.
They are necessary representation guards only; the actual stored type/body and
precise original object/source interpretation still require independent review. -/
run_cmd do
  liftTermElabM do
    let constants (label : String) (root : Expr) : MetaM (Array Name) := do
      let mut fuel := 65536
      let mut pending := [root]
      let mut seen : Std.HashSet ExprStructEq := {}
      let mut found : Array Name := #[]
      while let e :: rest := pending do
        pending := rest
        let key := ExprStructEq.mk e
        if !seen.contains key then
          if fuel == 0 then
            throwError "Raw stored-expression constant scan exceeded 65536 distinct structural nodes at {label}"
          fuel := fuel - 1
          seen := seen.insert key
          match e with
          | .const n _ =>
            if !found.contains n then found := found.push n
          | .app f a => pending := f :: a :: pending
          | .lam _ t body _ | .forallE _ t body _ => pending := t :: body :: pending
          | .letE _ t v body _ => pending := t :: v :: body :: pending
          | .mdata _ body => pending := body :: pending
          | .proj _ _ body => pending := body :: pending
          | _ => pure ()
      logInfo m!"FEIT_RAW_CONSTANT_SCAN_COMPLETE {label}: distinctNodes={(65536 - fuel : Nat)}"
      return found
    for target in #[`Feit.TrialityOriginalPointwiseTaylorSeriesR66.firstProjection,
        `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection,
        `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_pointwise_series] do
      let info ← getConstInfo target
      let some value := info.value? (allowOpaque := true)
        | throwError "Missing selected stored value {target}"
      let typeConstants ← constants s!"{target}:TYPE" info.type
      let valueConstants ← constants s!"{target}:VALUE" value
      let requiredType : Array Name :=
        if target == `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection then
          #[`Feit.TrialityOriginalFullCentralizerR58.originalParameter,
            `Feit.TrialityOriginalPointwiseTaylorSeriesR66.firstProjection]
        else if target == `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_pointwise_series then
          #[`Feit.TrialityOriginalFullCentralizerR58.originalParameter,
            `Feit.OriginalBDRActualTorusDataR57.rationalSeries,
            `Feit.TrialityOriginalCoprimeSourceR50.coprimeSeries]
        else #[]
      let requiredValue : Array Name :=
        if target == `Feit.TrialityOriginalPointwiseTaylorSeriesR66.firstProjection then
          #[`Feit.TrialityOriginalDualCycleR51.fixedEquiv, `Feit.FiniteModelFixedInclusionR12.fixedMap]
        else if target == `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection then
          #[`Feit.TrialityOriginalFullCentralizerR58.originalParameter]
        else
          #[`Feit.TrialityOriginalFullCentralizerR58.original_parameter_full_centralizer,
            `Feit.TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv_label,
            `Feit.TrialityOriginalPointwiseTaylorSeriesR66.original_parameter_projection]
      for n in requiredType do
        unless typeConstants.contains n do
          throwError "Selected stored type lacks required original-domain constant {target}: {n}"
      for n in requiredValue do
        unless valueConstants.contains n do
          throwError "Selected stored value lacks required retained application {target}: {n}"
      logInfo m!"FEIT_DERIVED_PARAMETER_VALUE_PASS {target}: requiredType={requiredType}; requiredValue={requiredValue}"
