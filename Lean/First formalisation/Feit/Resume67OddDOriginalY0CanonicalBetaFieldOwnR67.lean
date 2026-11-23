import Feit.AxiomGate
import Feit.OddDOriginalY0CanonicalBetaFieldR67

/-! Fresh strict audit of the SAME original y0 canonical beta. All stored
type/value expressions, including private and generated values, are mandatory.
The original field-engine domains and actual chart are displayed separately;
the same g/U/theta/beta and final exact fields are checked, not inferred from
literal controls alone. No old parent audit or proof is replayed. -/
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false

run_cmd do
  let declaration := `Feit.OddDOriginalY0CanonicalBetaFieldR67.original_y0_same_selected_canonical_beta_field
  let info ← getConstInfo declaration
  let some value := info.value? (allowOpaque := true)
    | throwError "Missing selected canonical-beta value"
  let dependencies ← Lean.collectAxioms declaration
  logInfo m!"FEIT_STRUCTURAL {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} typeMVar={info.type.hasMVar} valueMVar={value.hasMVar} typeFVar={info.type.hasFVar} valueFVar={value.hasFVar}"
  logInfo m!"FEIT_EXPORTED_AXIOMS {declaration}: {dependencies}"
  unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !value.hasSorry &&
      !value.hasSyntheticSorry && !info.type.hasMVar && !value.hasMVar &&
      !info.type.hasFVar && !value.hasFVar do
    throwError "Selected serialized expression contains a placeholder or free variable"

feit_assert_module_axioms Feit.OddDOriginalY0CanonicalBetaFieldR67
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalY0CanonicalBetaFieldR67.original_y0_same_selected_canonical_beta_field
feit_report_type Feit.OddDOriginalY0CanonicalBetaFieldR67.original_y0_same_selected_canonical_beta_field
#print Feit.OddDOriginalY0CanonicalBetaFieldR67.original_y0_same_selected_canonical_beta_field

run_cmd do
  liftTermElabM do
    let declaration := `Feit.OddDOriginalY0CanonicalBetaFieldR67.original_y0_same_selected_canonical_beta_field
    let info ← getConstInfo declaration
    unless ← isProp info.type do
      throwError "Expected proposition-valued original theorem"
    let required : Array Name := #[ `G, `Classes, `D, `A, `N, `chi, `z0, `omega, `hz02, `hz0ne, `F, `sDual, `pDual, `hLang, `k, `reflection, `cParam, `hk2, `hs4, `hs2, `hCentreWords, `p, `rankS, `KCharge, `fCharge, `zetaCharge, `hPrimitiveCharge, `hOddCharge, `ACharge, `HCharge, `cliffCharge, `hFaithfulCharge, `zDualCharge, `hzDualCharge, `hScalarCharge, `bCharge, `uPlusCharge, `uZeroCharge, `hLiftCharge, `hPlusSquareCharge, `hZeroSquareCharge, `hPlusZeroCharge, `scalarFCharge, `PhiCharge, `hIntertwineCharge, `hCoefficientsCharge, `hFPlusCharge, `hFZeroCharge, `TCharge, `tailCharge, `hLiteralTCharge, `hPlusTailCharge, `hZeroTailCharge, `hFTailCharge, `ECharge, `JCharge, `planeFactorsCharge, `hLiteralFactorsCharge, `hPlusECharge, `hZeroECharge, `hPlusJCharge, `hZeroJCharge, `hFECharge, `hFJCharge, `xCharge, `piSCCharge, `hPiScalarCharge, `FqBarCharge, `hCoverSquareCharge, `hProjectionCharge, `hActualFCharge, `MCharge, `firstCharge, `hZeroMCharge, `hMWordCharge, `hMSquareCharge, `hESquareCharge, `hJSquareCharge, `hMMCharge, `hEECharge, `hJJCharge, `hEJCharge, `hMECharge, `hMJCharge, `hPlusMCharge, `bPrimeCharge, `hPrimeCharge, `hReflectionCharge, `pairCharge, `hDualityCharge, `Dtilde, `Ftilde, `q, `hfixedLift, `hkernelCentral, `sTilde, `hqs, `hFsTilde, `R, `hR, `hcommon, `T, `hsT, `hkernelT, `isMaxSplit, `hT, `hTtransport, `hGM, `LabelO, `LabelJ, `HO, `HJ, `orthogonal, `typeA, `hOrthogonal, `hTypeA, `graph, `graphGroup, `hGraph, `dual, `hDual, `cusp, `staircase, `hCuspGraph, `hCuspRat, `hStaircaseRat, `coefficientO, `coefficientJ, `coefficientTuple, `hCoefficientO, `hCoefficientJ, `hCoefficientTuple, `transport, `hTransport, `lineEquiv, `character, `hG, `hN, `hcomplex, `hSV, `hConjugation, `hCentral, `rho, `hrho, `rClass, `hr, `Ac, `pc, `Fc, `hc, `c0, `Drho, `Gamma, `Y, `hTaylor, `hY, `U, `theta, `ell, `hTheta, `opp, `hGGGR, `hs, `D1, `D2, `DA, `OG, `OH, `O1, `O2, `factorsG, `factorsH, `c1, `c2, `num, `den, `hookA, `hCusp1, `hCusp2, `hHook, `hg, `hh, `hOG, `hOH, `hJordan, `hUN, `hchi, `Fq, `psi, `hpsi, `dim, `pi, `X, `hTrace, `VDual, `VPrimal, `QDual, `QPrimal, `BDual, `BPrimal, `SODual, `SOPrimal, `dualCover, `toOriginalDual, `hNaturalDualSquare, `HPrimal, `APrimal, `cliffPrimal, `hCliffPrimal, `primalCover, `iN, `hInjectiveN, `FPrimal, `hFixedPointsN, `iNZ, `hCentreInclusion, `hPrimalScalar, `EPrimal, `hPrimalUnit, `hPrimalOrthogonal, `volumeCoeff, `hPrimalVolume, `scalarInclusion, `BTrace, `hNaturalTrace, `FZCharge, `hCentralFrobenius, `rootFDual, `rootFPrimal, `hRootFDual, `hRootFPrimal, `hRootFAdjoint, `finitePair, `hPairDescent, `hCanonicalPairing, `hScalarAlgebra, `JChain, `lengths, `coeff, `hcoeff, `hodd, `hchainDim, `hchainMult, `C, `indexChart, `Pbar, `Ubar, `piK, `hNaturalChain, `hChainGram, `rootCount, `xRoot, `yRoot, `rootScale, `hroot, `hRadical, `hShift, `hcentre ]
    let requiredContexts : Array Name := #[`hClass, `chosen, `U0, `theta0, `eN, `chart, `piF, `BChain]
    let get (xs : Array (Name × Expr)) (n : Name) : MetaM Expr := do
      let some pair := xs.find? (fun pair => pair.1 == n)
        | throwError "Missing SAME-object input {n}"
      return pair.2
    let has (e : Expr) (n : Name) : Bool :=
      (Expr.find? (fun t => t.isConstOf n) e).isSome
    let mentions (e x : Expr) : Bool := (Expr.find? (fun t => t == x) e).isSome
    let rec visit (fuel : Nat) (e : Expr) (xs : Array (Name × Expr)) :
        MetaM (Array Name × Nat) := do
      match fuel with
      | 0 => throwError "Stored original/chart telescope exceeded its 512-node bound"
      | fuel + 1 =>
        match e with
        | .forallE n t body bi =>
          if requiredContexts.contains n ||
              #[`beta, `gPair, `hpositive, `hline, `hformula, `hdegree, `hfield,
                `hThetaField, `hproper, `hNoncentral, `hSurjective, `hRadicalEquiv,
                `hDimOne, `hirr, `hchiField, `hbetaField, `hmatched, `hActor,
                `hseparate, `hcoords, `hCanonicalBeta].contains n then
            throwError "Unexpected supplied selection/projector/field/properness outcome {n}"
          withLocalDecl n bi t fun x => do
            logInfo m!"FEIT_STORED_Y0_BINDER {n}: {t}"
            if required.contains n then
              logInfo m!"FEIT_STORED_REQUIRED_INPUT {n}: {t}"
            let found ← visit fuel (body.instantiate1 x) (xs.push (n,x))
            return (found.1, found.2 + 1)
        | .letE n t value body nondep =>
          unless requiredContexts.contains n do
            throwError "Unexpected outer context {n}"
          if n == `hClass then
            unless value.getAppFn.isConstOf
                ``Feit.OddDOriginalY0CommonClassR66.original_y0_common_supported_class do
              throwError "Common class is not produced by the exact original Taylor theorem"
          if n == `chosen then
            unless value.getAppFn.isConstOf ``Classical.choose && mentions value (← get xs `hClass) do
              throwError "Selected class is not the SAME proof-backed common class"
          if n == `U0 then
            unless has value ``Subgroup.subgroupOf && mentions value (← get xs `chosen) do
              throwError "U0 is not the literal selected subgroupOf"
          if n == `theta0 then
            unless value.getAppFn.isConstOf ``Feit.OddDOriginalSubgroupProjectorTransportR65.thetaInSubgroup &&
                mentions value (← get xs `chosen) do
              throwError "theta0 is not the actual selected pullback"
          if n == `piF then
            unless mentions value (← get xs `chart) && mentions value (← get xs `pi) &&
                mentions value (← get xs `eN) do
              throwError "Rational cover is not constructed from SAME chart/pi/fixed equivalence"
          logInfo m!"FEIT_STORED_Y0_CONTEXT {n}: {t} := {value}"
          withLetDecl n t value (nondep := nondep) fun x => do
            let found ← visit fuel (body.instantiate1 x) (xs.push (n,x))
            return (found.1.push n,found.2)
        | .mdata _ body => visit fuel body xs
        | _ =>
          logInfo m!"FEIT_STORED_Y0_CONCLUSION {e}"
          for n in required do
            unless (xs.filter (fun pair => pair.1 == n)).size == 1 do
              throwError "Expected exactly one original/chart domain {n}"
          let actualChi ← get xs `chi
          let actualP ← get xs `p
          let expectedCentre ← mkAppM
            ``Feit.OddDOriginalSpinRadicalGroupR67.OriginalFiniteCentreInput
            #[actualP, ← get xs `FPrimal]
          unless ← isDefEq (← inferType (← get xs `hcentre)) expectedCentre do
            throwError "Finite-centre domain is not the SAME universe-general original provider"
          logInfo m!"FEIT_Y0_FINITE_CENTRE_PROVIDER {expectedCentre}"
          let actualG ← get xs `G
          let actualN ← get xs `N
          let actualRho ← get xs `rho
          let inclusion ← mkAppM ``Subgroup.subtype #[actualN]
          let expectedAbove ← mkAppM ``Feit.Irr.LiesAbove #[inclusion,actualChi,actualRho]
          unless ← isDefEq (← inferType (← get xs `hchi)) expectedAbove do
            throwError "Occurrence is not SAME GIVEN chi under rho"
          let mut result := e
          for index in [:2] do
            unless result.getAppFn.isConstOf ``And && result.getAppArgs.size == 2 do
              throwError "Expected original rho line and unique support before g"
            let clause := result.getAppArgs[0]!
            if index == 0 then
              unless clause.getAppFn.isConstOf ``Eq && has clause ``Module.finrank &&
                  mentions clause actualRho && mentions clause (← get xs `chosen) do
                throwError "Rho line is not at SAME selected class"
            if index == 1 then
              unless clause.isForall && mentions clause (← get xs `chosen) do
                throwError "Expected unique positive Taylor support at chosen"
            logInfo m!"FEIT_Y0_COMMON_CLAUSE {index}: {clause}"
            result := result.getAppArgs[1]!
          unless result.getAppFn.isConstOf ``Exists && result.getAppArgs.size == 2 do
            throwError "Expected actual prescribed-chi conjugation g as output"
          match result.getAppArgs[1]! with
          | .lam gn gt gb gbi =>
            unless ← isDefEq gt actualG do
              throwError "Conjugating output is not in SAME ambient G"
            withLocalDecl gn gbi gt fun g => do
              logInfo m!"FEIT_Y0_GIVEN_CONJUGATOR {gn}: {gt}"
              let rec resultContexts (left : Nat) (r : Expr) (ys : Array (Name × Expr)) : MetaM Unit := do
                match left with
                | k + 1 =>
                  match r with
                  | .letE n t value body nondep =>
                    unless (k == 1 && n == `Ug) || (k == 0 && n == `thetag) do
                      throwError "Expected exactly Ug and thetag result lets"
                    unless mentions value g do
                      throwError "Result pair does not use SAME output g"
                    if n == `Ug then
                      unless has value ``Subgroup.map && mentions value (← get xs `U0) do
                        throwError "Ug is not the SAME selected subgroup conjugate"
                    if n == `thetag then
                      unless value.getAppFn.isConstOf ``Feit.OddDOriginalY0GivenPairLineR66.conjugatedTheta &&
                          mentions value (← get xs `theta0) do
                        throwError "thetag is not the SAME selected theta conjugate"
                    logInfo m!"FEIT_Y0_RESULT_CONTEXT {n}: {t} := {value}"
                    withLetDecl n t value (nondep := nondep) fun x =>
                      resultContexts k (body.instantiate1 x) (ys.push (n,x))
                  | _ => throwError "Missing literal output pair context"
                | 0 =>
                  let Ug ← get ys `Ug
                  let thetag ← get ys `thetag
                  let mut tail := r
                  for index in [:2] do
                    unless tail.getAppFn.isConstOf ``And && tail.getAppArgs.size == 2 do
                      throwError "Expected SAME projector line and derived irreducibility"
                    let clause := tail.getAppArgs[0]!
                    unless mentions clause actualChi && mentions clause Ug && mentions clause thetag do
                      throwError "Projector conclusion changes chi/Ug/thetag"
                    if index == 0 then
                      unless clause.getAppFn.isConstOf ``Eq && has clause ``Module.finrank do
                        throwError "Expected dimension-one projector equality"
                    if index == 1 then
                      unless clause.getAppFn.isConstOf ``Representation.IsIrreducible do
                        throwError "Expected derived canonical projector irreducibility"
                    logInfo m!"FEIT_Y0_PROJECTOR_CLAUSE {index}: {clause}"
                    tail := tail.getAppArgs[1]!
                  unless tail.getAppFn.isConstOf ``Exists && tail.getAppArgs.size == 2 do
                    throwError "Expected canonical beta as existential output"
                  match tail.getAppArgs[1]! with
                  | .lam bn bt bb bbi =>
                    unless bt.getAppFn.isConstOf ``Feit.Irr &&
                        has bt ``Feit.SelectorStabilizerGeometryR2.originalLower &&
                        mentions bt Ug && mentions bt thetag do
                      throwError "Beta is not a character of SAME literal pair stabilizer"
                    withLocalDecl bn bbi bt fun beta => do
                      logInfo m!"FEIT_Y0_CANONICAL_BETA {bn}: {bt}"
                      let mut clauses := bb.instantiate1 beta
                      let thetaDegree ← mkAppM ``Feit.Irr.degree #[thetag]
                      let thetaField ← mkAppM ``Feit.Irr.field #[thetag]
                      let betaDegree ← mkAppM ``Feit.Irr.degree #[beta]
                      let chiField ← mkAppM ``Feit.Irr.field #[actualChi]
                      let betaField ← mkAppM ``Feit.Irr.field #[beta]
                      let primeField ← mkAppM ``Feit.cyclotomicField #[actualP]
                      let compositum ← mkAppM ``Max.max #[chiField,primeField]
                      for index in [:8] do
                        unless clauses.getAppFn.isConstOf ``And && clauses.getAppArgs.size == 2 do
                          throwError "Expected all eight leading canonical-beta facts"
                        let clause := clauses.getAppArgs[0]!
                        if index == 0 then
                          unless clause.getAppFn.isConstOf ``LT.lt &&
                              has clause ``Feit.SelectorStabilizerGeometryR2.originalLower &&
                              mentions clause Ug && mentions clause thetag do
                            throwError "Expected SAME literal lower properness"
                        if index == 1 then
                          unless ← isDefEq clause (← mkEq thetaDegree (mkNatLit 1)) do
                            throwError "Expected actual thetag degree one"
                        if index == 2 then
                          unless ← isDefEq clause (← mkEq thetaField primeField) do
                            throwError "Expected SAME thetag field CFp"
                        if index == 3 then
                          unless clause.isForall && mentions clause beta && mentions clause actualChi &&
                              has clause ``Feit.SourceSelectorCoverR2.betaRepresentation do
                            throwError "Expected canonical whole projector trace"
                        if index == 4 then
                          unless ← isDefEq clause (← mkEq betaDegree (mkNatLit 1)) do
                            throwError "Expected SAME beta degree one"
                        if index == 5 then
                          unless clause.getAppFn.isConstOf ``Eq &&
                              has clause ``Feit.characterInnerProduct && mentions clause beta &&
                              mentions clause actualChi do
                            throwError "Expected actual beta/chi restriction multiplicity one"
                        if index == 6 then
                          unless ← isDefEq clause (← mkAppM ``LE.le #[chiField,primeField]) do
                            throwError "Expected GIVEN chi field upper bound at SAME p"
                        if index == 7 then
                          unless ← isDefEq clause (← mkEq betaField compositum) do
                            throwError "Expected SAME beta.field = GIVEN chi.field join CFp"
                        logInfo m!"FEIT_Y0_CANONICAL_BETA_CLAUSE {index}: {clause}"
                        clauses := clauses.getAppArgs[1]!
                      unless ← isDefEq clauses (← mkEq betaField primeField) do
                        throwError "Expected final SAME beta.field=CFp"
                      logInfo m!"FEIT_Y0_EXACT_PRIME_FIELD {clauses}"
                  | _ => throwError "Malformed beta predicate"
              resultContexts 2 (gb.instantiate1 g) #[]
          | _ => throwError "Malformed conjugator predicate"
          return (#[],0)
    let (contexts, count) ← visit 512 info.type #[]
    for n in requiredContexts do
      unless (contexts.filter (· == n)).size == 1 do
        throwError "Expected exactly one original constructed context {n}"
    unless count == 293 && contexts.size == 8 do
      throwError "Expected293 original/chart domains and8 outer constructed lets"
    logInfo m!"FEIT_STORED_Y0_CONTEXT_PASS {count} domains; {required.size} names; {contexts.size} outer lets; SAME g and beta checked"

run_cmd do
  let environment ← getEnv
  let moduleName := `Feit.OddDOriginalY0CanonicalBetaFieldR67
  let some moduleIndex := environment.getModuleIdx? moduleName
    | throwError "Missing original canonical-beta module"
  let some moduleData := environment.header.moduleData[moduleIndex.toNat]?
    | throwError "Missing complete module inventory"
  for declaration in moduleData.constNames do
    let info ← getConstInfo declaration
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry &&
        !info.type.hasMVar && !info.type.hasFVar do
      throwError "Inventory type contains a placeholder/free variable: {declaration}"
    let some value := info.value? (allowOpaque := true)
      | throwError "Unexpected valueless declaration in this theorem/definition-only module: {declaration}"
    unless !value.hasSorry && !value.hasSyntheticSorry && !value.hasMVar && !value.hasFVar do
      throwError "Inventory value contains a placeholder/free variable: {declaration}"
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .opaqueInfo _ => "opaque"
      | _ => "other"
    logInfo m!"FEIT_INVENTORY {moduleName} {declaration} {kind}"

run_cmd do
  let target := `Feit.OddDOriginalY0CanonicalBetaFieldR67.original_y0_same_selected_canonical_beta_field
  let info ← getConstInfo target
  let some value := info.value? (allowOpaque := true) | throwError "Missing public value"
  let common := `Feit.OddDOriginalY0CommonClassR66.original_y0_common_supported_class
  unless (Expr.find? (fun e => e.isConstOf common) info.type).isSome do
    throwError "Missing exact CommonClass producer in original constructed telescope"
  logInfo m!"FEIT_Y0_PROVIDER_USE {common} TYPE"
  for provider in #[
      `Feit.OddDOriginalY0NaturalCoverPairingR67.original_y0_natural_cover_given_field_le,
      `Feit.OddDOriginalSpinRadicalThetaR58.theta_field,
      `Feit.OddDOriginalSpinRadicalThetaR58.theta_apply,
      `Feit.OddDOriginalSpinRadicalGroupR67.originalU_isPGroup,
      `Feit.OddDOriginalSpinRadicalGroupR67.originalU_noncentral] do
    unless (Expr.find? (fun e => e.isConstOf provider) value).isSome do
      throwError "Missing exact actual public provider use {provider}"
    logInfo m!"FEIT_Y0_PROVIDER_USE {provider} VALUE"
  let helper := Lean.mkPrivateNameCore `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.canonical_beta_line_field
  unless (Expr.find? (fun e => e.isConstOf helper) value).isSome do
    throwError "Missing same canonical-line beta helper application"
  let helperInfo ← getConstInfo helper
  let some helperValue := helperInfo.value? (allowOpaque := true)
    | throwError "Missing complete canonical-line helper value"
  let lineHelper := Lean.mkPrivateNameCore `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.irreducible_of_line
  unless (Expr.find? (fun e => e.isConstOf lineHelper) helperValue).isSome do
    throwError "Canonical beta helper must use the actual dimension-one representation lemma"
  let lineInfo ← getConstInfo lineHelper
  let some lineValue := lineInfo.value? (allowOpaque := true)
    | throwError "Missing dimension-one helper value"
  logInfo m!"FEIT_Y0_LINE_HELPER_TYPE {lineInfo.type}"
  logInfo m!"FEIT_Y0_LINE_HELPER_VALUE {lineValue}"
  for provider in #[``Representation.irreducible_iff_isSimpleModule_asModule,
      ``is_simple_module_of_finrank_eq_one] do
    unless (Expr.find? (fun e => e.isConstOf provider) lineValue).isSome do
      throwError "Dimension-one helper omits actual public API {provider}"
    logInfo m!"FEIT_Y0_PROVIDER_USE {provider} LINE_HELPER"
  for provider in #[`Feit.GradedSelectorCharacterR2.beta,
      `Feit.GradedSelectorCharacterR2.beta_apply,
      `Feit.GradedSelectorCharacterR2.beta_field_bounds,
      `Feit.GradedSelectorCharacterR2.multiplicity_one] do
    unless (Expr.find? (fun e => e.isConstOf provider) helperValue).isSome do
      throwError "Canonical beta helper omits public character provider {provider}"
    logInfo m!"FEIT_Y0_PROVIDER_USE {provider} CANONICAL_HELPER"
