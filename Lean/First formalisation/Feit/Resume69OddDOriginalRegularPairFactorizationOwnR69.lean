import Feit.AxiomGate
import Feit.OddDOriginalRegularPairFactorizationR69

/-! Focused original regular-times-pair audit. The full original public TYPE
is compared with an independently elaborated frozen contract, including all
original domain types and the three constructed contexts. This contract does
not prove the result. All current module values receive raw flags and axiom
checks; authored bodies and exact imported private interfaces are displayed.
Direct provider scans are bounded, memoized and fail closed without unfolding.
Actual output and source review remain necessary. -/
noncomputable section
open scoped Classical
open Lean Meta Elab Command
set_option Elab.async false
set_option pp.maxSteps 30000
set_option pp.deepTerms false
namespace Feit.Resume69OddDOriginalRegularPairFactorizationOwnR69
open OddDOriginalRegularPairFactorizationR69
open scoped BigOperators Matrix
open Polynomial Module
open OddDOriginalY0NaturalCoverPairingR67
open IsotypicStabilizerTraceR2 OddDOriginalSubgroupProjectorTransportR65
open SelectorStabilizerGeometryR2 OddDOriginalY0GivenPairLineR66
open OddDOriginalDistinctComponentR59 OddDOriginalCuspDenominatorR59
open OddDOriginalSpinRadicalThetaR58 OddDOriginalSpinRadicalGroupR67
open OddDOriginalOrthogonalOddChainsR58 CenteredJordanSumR2 CenteredStringHermitianR2
open OddDOriginalEquivariantSpinEmbeddingR59 OddDOriginalFixedVolumeLowerR59

local macro "cachedFixedEquiv" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.fixedEquiv)).raw⟩

local macro "cachedRationalChart" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.rationalChart)).raw⟩

local macro "cachedChartTrace" : term =>
  pure ⟨(Lean.mkCIdent (Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0CanonicalBetaFieldR67
    `Feit.OddDOriginalY0CanonicalBetaFieldR67.chart_trace_cayley)).raw⟩


private def expectedMain : Prop :=
  ∀ {G HPrimal : Type} [Group G] [Group HPrimal]
    (N : Subgroup G) [N.Normal] [Group.IsPerfect N]
    (p : ℕ) [Fact p.Prime]
    {Fq : Type} [Field Fq] [Finite Fq] [Algebra (ZMod p) Fq]
    {KCharge : Type*} [Field KCharge] [Algebra Fq KCharge]
    [Algebra.IsAlgebraic Fq KCharge]
    (iN : N →* HPrimal) (hInjectiveN : Function.Injective iN)
    (FPrimal : HPrimal →* HPrimal)
    (hFixedPointsN : ∀ h : HPrimal, FPrimal h = h ↔ ∃ n : N, iN n = h)
    (iNZ : Subgroup.center N →* Subgroup.center HPrimal)
    (hCentreInclusion : ∀ z : Subgroup.center N, (iNZ z : HPrimal) = iN (z : N))
    (U0 : Subgroup N) (theta0 : Irr U0)
    (dim : ℕ) (pi : N →* (Matrix (Fin dim) (Fin dim) Fq)ˣ)
    (X0 : Matrix (Fin dim) (Fin dim) Fq) (psi : AddChar (ZMod p) ℂ)
    (hTrace0 : ∀ u : U0, theta0 u = psi (Algebra.trace (ZMod p) Fq (Matrix.trace
      (X0 * AllCharacteristicCayleyR2.cayley (2 : Fq)⁻¹ (2 : Fq)⁻¹ (pi u.val).val))))
    (htwo : (2 : Fq) ≠ 0) (rank fCharge : ℕ) (hn : 5 ≤ rank)
    {JChain : Type*} [Fintype JChain] [DecidableEq JChain]
    (lengths : JChain → ℕ) (coeff : JChain → Fq)
    (hcoeff : ∀ j, coeff j ≠ 0) (hodd : ∀ j, Odd (lengths j))
    (hchainDim : ∑ j, lengths j = 2 * rank)
    (C : (Matrix (Fin dim) (Fin dim) Fq)ˣ) (indexChart : Fin dim ≃ Index lengths),
    let eN := cachedFixedEquiv iN hInjectiveN FPrimal hFixedPointsN
    let chart := cachedRationalChart C indexChart
    let piF : fixedSpin FPrimal →* (ChainMatrix (F := Fq) lengths)ˣ :=
      (Units.map chart.toMonoidHom).comp (pi.comp eN.symm.toMonoidHom)
    ∀ (Pbar Ubar : Subgroup HPrimal)
      (piK : HPrimal →* (ChainMatrix (F := KCharge) lengths)ˣ)
      (rootCount : ℕ) (xRoot : Fin rootCount → KCharge → HPrimal)
      (yRoot : Fin rootCount → KCharge → (ChainMatrix (F := KCharge) lengths)ˣ)
      (rootScale : Fin rootCount → KCharge)
      (hroot : OriginalRootInput lengths coeff hcoeff hodd FPrimal Pbar Ubar
        piK piF rootCount xRoot yRoot rootScale)
      (hRadical : U0 = Ubar.comap iN)
      (hShift : chart X0 = shiftOperator lengths Fq)
      [IsAlgClosed KCharge] [Algebra (ZMod p) KCharge]
      [IsScalarTower (ZMod p) Fq KCharge]
      (hpPrimal : Odd p) (hfPrimal : 0 < fCharge)
      (hCardPrimal : Nat.card Fq = p ^ fCharge)
      (TReg HStandard : Type) [CommGroup TReg] [Group HStandard]
      (sigmaPrime : KCharge ≃+* KCharge) (hSigmaPrime : ∀ x, sigmaPrime x = x ^ p)
      (phiPinned graphPinned : MulAut HStandard)
      (hPinnedCommute : Commute phiPinned graphPinned)
      (hPinnedGraphTwo : graphPinned ^ 2 = 1) (primalTwist : Bool)
      (piStandard : HStandard →* (ChainMatrix (F := KCharge) lengths)ˣ)
      (ePin : HPrimal ≃* HStandard)
      (Cpin Qpin : (ChainMatrix (F := KCharge) lengths)ˣ)
      (Bstandard : ChainMatrix (F := KCharge) lengths)
      (hPrimeNatural : ∀ h, piStandard (phiPinned h) =
        MatrixGraphFrobeniusR3.coefficients sigmaPrime (piStandard h))
      (hGraphNatural : ∀ h, piStandard (graphPinned h) = Qpin * piStandard h * Qpin⁻¹)
      (hPinnedCover : ∀ h, piK h = Cpin⁻¹ * piStandard (ePin h) * Cpin)
      (hPinnedGram : (gram lengths coeff).map (algebraMap Fq KCharge) =
        Cpin.val.transpose * Bstandard * Cpin.val)
      (hStandardPrime : Bstandard.map sigmaPrime = Bstandard)
      (hGraphGram : Qpin.val.transpose * Bstandard * Qpin.val = Bstandard)
      (hGraphDet : Matrix.det Qpin.val = -1) (hGraphSquare : Qpin ^ 2 = 1)
      (hGraphPrime : MatrixGraphFrobeniusR3.coefficients sigmaPrime Qpin = Qpin)
      (hPinnedBasis : MatrixGraphFrobeniusR3.coefficients
        (FiniteFieldFixedMatricesR3.qFrobeniusEquiv Fq KCharge) Cpin =
          Qpin ^ primalTwist.toNat * Cpin)
      (jReg : Subgroup.center HPrimal →* TReg)
      (FTReg : TReg →* TReg)
      (FZPrimal : Subgroup.center HPrimal →* Subgroup.center HPrimal)
      (hFZPrimal : ∀ z : Subgroup.center HPrimal,
        FPrimal (z : HPrimal) = (FZPrimal z : HPrimal))
      (hjFReg : ∀ z : Subgroup.center HPrimal, FTReg (jReg z) = jReg (FZPrimal z))
      (hPinnedF : ∀ h, ePin (FPrimal h) =
        (phiPinned ^ fCharge * graphPinned ^ primalTwist.toNat) (ePin h))
      (modelReg : G ≃*
        (OddDOriginalEquivariantSpinEmbeddingR59.quotientFrobenius
          jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).eqLocus
          (MonoidHom.id ((HPrimal × TReg) ⧸
            OddDOriginalDiagonalQuotientR57.diagonalKernel jReg)))
      (hNmodel : N = (OddDOriginalEquivariantSpinEmbeddingR59.rationalSpin
        jReg FPrimal FTReg FZPrimal hFZPrimal hjFReg).range.comap modelReg.toMonoidHom)
      (hjReg : Function.Injective jReg)
      (hModelInclusion : ∀ n : N, (modelReg n.val).val =
        OddDOriginalBoundaryCoordinatesR57.spin jReg (iN n))
      (hNaturalKernel : ∀ h, piStandard h = 1 →
        h ∈ Subgroup.center HStandard ∧ h ^ 2 = 1)
      (hGeometricOnto : ∀ M : (ChainMatrix (F := KCharge) lengths)ˣ,
        M.val.transpose * Bstandard * M.val = Bstandard →
          Matrix.det M.val = 1 → ∃ h, piStandard h = M)
      (hLangTReg : ∀ t : TReg, ∃ b : TReg, FTReg b * b⁻¹ = t)
      (hStandardGLS : StandardAdjointAutomorphismInput
        rank p phiPinned graphPinned hPinnedCommute),
    ∀ alpha : MulAut N, ∃ aReg : G,
      ∃ bPair : EmbeddedPairAutomorphismsR3.pairStabilizer U0 theta0,
        alpha = MulAut.conjNormal (H := N) aReg * (bPair : MulAut N)

private def expectedFixedEquivType :=
  ∀ {N H : Type*} [Group N] [Group H]
    (i : N →* H) (hi : Function.Injective i) (F : H →* H)
    (hF : ∀ h, F h = h ↔ ∃ n, i n = h),
    N ≃* fixedSpin F

private def expectedRationalChartType :=
  ∀ {F : Type*} [Field F]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : (Matrix I I F)ˣ) (e : I ≃ J),
    Matrix I I F ≃ₐ[F] Matrix J J F

private def expectedChartTraceType : Prop :=
  ∀ {F : Type*} [Field F]
    {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (C : (Matrix I I F)ˣ) (e : I ≃ J) (X A : Matrix I I F),
    Matrix.trace (cachedRationalChart C e X *
      AllCharacteristicCayleyR2.cayley (2 : F)⁻¹ (2 : F)⁻¹ (cachedRationalChart C e A)) =
    Matrix.trace (X * AllCharacteristicCayleyR2.cayley (2 : F)⁻¹ (2 : F)⁻¹ A)

run_cmd do
  let moduleName := `Feit.OddDOriginalRegularPairFactorizationR69
  let privateName (n : Name) := Lean.mkPrivateNameCore moduleName (moduleName ++ n)
  let publicNames : Array Name := #[`StandardAdjointAutomorphismInput,
    `original_chart_regular_factorization]
  let authored : Array Name := #[`originalSimpleProjection,
    `originalSimpleProjection_surjective,
    `originalSimpleProjection_kernel,
    `originalSimpleImage_normal,
    `originalSimpleProjection_conj,
    `originalDescent_conj,
    `faithful_two_generator_transfer,
    `corrected_two_generator_factorization,
    `faithful_regular_normal,
    `literalImageEquiv,
    `literalImageEquiv_conjugation,
    `literalImageEquiv_conjugation_aut,
    `standard_regular_image,
    `standardCentreAction,
    `standardCentreAction_value,
    `standardAdjointFixed,
    `standardFixedProjection,
    `standardSimpleImage,
    `fixed_conjugate_of_adjoint_fixed,
    `standardSimpleImage_normal,
    `centre_map_eq,
    `centreQuotientEquiv,
    `centreQuotientEquiv_value,
    `standardFixedAction,
    `standardFixedAction_mem,
    `standardSimpleAction,
    `standardFrobenius,
    `standardFrobenius_commute_prime,
    `standardFrobenius_commute_graph,
    `StandardAdjointAutomorphismInput,
    `adjoint_model_frobenius_square,
    `adjointFixedModelEquiv,
    `originalToStandardFixed,
    `originalToStandardFixed_surjective,
    `original_standard_image_square,
    `original_standard_image_map,
    `original_standard_generator_square,
    `original_pinned_regular_factorization,
    `original_iN_spinIntoN,
    `original_regular_symm_value,
    `original_radical_image,
    `original_chart_regular_factorization]
  let cached (n : Name) := Lean.mkPrivateNameCore
    `Feit.OddDOriginalY0CanonicalBetaFieldR67
    (`Feit.OddDOriginalY0CanonicalBetaFieldR67 ++ n)
  let cacheNames := #[cached `fixedEquiv, cached `rationalChart, cached `chart_trace_cayley]
  let providers := #[
    `Feit.OddDOriginalPinnedRegularGeneratorsR67.original_regular_generators,
    `Feit.OddDOriginalRegularAdjointProjectionR67.kappa_surjective,
    `Feit.OddDOriginalRegularAdjointProjectionR67.kappa_N_square,
    `Feit.CenterQuotientAutomorphisms.automorphismHom_injective,
    `Feit.EmbeddedPairAutomorphismsR3.mem_of_equiv]
  for declaration in (authored.map fun n =>
      if publicNames.contains n then moduleName ++ n else privateName n) ++ cacheNames ++ providers do
    let info ← getConstInfo declaration
    let some value := info.value? (allowOpaque := true)
      | throwError "Missing authored/provider value {declaration}"
    unless !info.type.hasSorry && !info.type.hasSyntheticSorry && !info.type.hasMVar &&
        !info.type.hasFVar && !value.hasSorry && !value.hasSyntheticSorry &&
        !value.hasMVar && !value.hasFVar do
      throwError "Serialized placeholder/free variable in {declaration}"
    let axioms ← Lean.collectAxioms declaration
    for a in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {declaration}"
    logInfo m!"FEIT_EIGHT_FLAGS {declaration} typeSorry={info.type.hasSorry} typeSynthetic={info.type.hasSyntheticSorry} typeMVar={info.type.hasMVar} typeFVar={info.type.hasFVar} valueSorry={value.hasSorry} valueSynthetic={value.hasSyntheticSorry} valueMVar={value.hasMVar} valueFVar={value.hasFVar}"
    logInfo m!"FEIT_AXIOMS {declaration}: {axioms}"
    logInfo m!"FEIT_TYPE {declaration}: {info.type}"
    if !(providers.contains declaration) && !(cacheNames.contains declaration) then
      logInfo m!"FEIT_VALUE {declaration}: {value}"
  liftTermElabM do
    let compare (actual expected : Name) : MetaM Unit := do
      let ai ← getConstInfo actual
      let a := mkConst actual (ai.levelParams.map Level.param)
      let e ← mkConstWithFreshMVarLevels expected
      let ei ← getConstInfo expected
      unless ei.levelParams.length == ai.levelParams.length do
        throwError "Universe parameter count differs for {actual} / {expected}"
      let some ev := ei.value? (allowOpaque := true)
        | throwError "Missing expected contract {expected}"
      let expectedType := ev.instantiateLevelParams ei.levelParams e.constLevels!
      let actualType ← inferType a
      unless ← isDefEq actualType expectedType do
        throwError "Complete TYPE differs from frozen original contract: {actual}"
      let actualLevels := ai.levelParams.map Level.param
      let expectedLevels ← e.constLevels!.mapM instantiateLevelMVars
      unless expectedLevels.length == actualLevels.length &&
          expectedLevels.all (fun u => actualLevels.contains u) &&
          actualLevels.all (fun u => expectedLevels.contains u) do
        throwError "Expected universe levels are not a rigid parameter bijection for {actual}: {expectedLevels} / {actualLevels}"
      logInfo m!"FEIT_COMPLETE_TYPE {actual} expected={expected} levels={actualLevels}/{expectedLevels} rigidBijection=true"
    compare (moduleName ++ `original_chart_regular_factorization)
      ``expectedMain
    compare (cached `fixedEquiv) ``expectedFixedEquivType
    compare (cached `rationalChart) ``expectedRationalChartType
    compare (cached `chart_trace_cayley) ``expectedChartTraceType
    let ti ← getConstInfo (moduleName ++ `original_chart_regular_factorization)
    let rec visit (fuel : Nat) (ty : Expr) (domains lets : Nat) : MetaM Unit := do
      match fuel with
      | 0 => throwError "Original telescope bound256 exceeded"
      | fuel+1 =>
        match ty with
        | .forallE n t b bi =>
          if n == `alpha then
            logInfo m!"FEIT_ORIGINAL_RESULT domains={domains} lets={lets}: {ty}"
            unless lets == 3 do throwError "Expected exact eN/chart/piF contexts"
            unless ty.isForall do throwError "Expected actual alpha quantifier"
          else
            logInfo m!"FEIT_ORIGINAL_DOMAIN {domains} {n} {reprStr bi}: {t}"
            withLocalDecl n bi t fun x => visit fuel (b.instantiate1 x) (domains+1) lets
        | .letE n t v b nondep =>
          unless #[`eN, `chart, `piF][lets]? == some n do
            throwError "Unexpected original context {n} at {lets}"
          logInfo m!"FEIT_ORIGINAL_CONTEXT {n}: {t} := {v}"
          withLetDecl n t v (nondep := nondep) fun x => visit fuel (b.instantiate1 x) domains (lets+1)
        | .mdata _ b => visit fuel b domains lets
        | _ => throwError "Original result reached without literal alpha"
    visit 256 ti.type 0 0
  logInfo "FEIT_PROVENANCE_NON_GATING module=Feit.OddDOriginalRegularPairFactorizationR69 priorV6Found=3 priorV6CappedInconclusive=1 priorV6NotAssessed=10 newScan=false companionSHA256=7e5570793f90f40116eb1359b765803fdd6f2f8e2790db1f4266f41d2054eb9c"

feit_assert_module_axioms Feit.OddDOriginalRegularPairFactorizationR69
feit_assert_no_direct_conclusion_hypothesis Feit.OddDOriginalRegularPairFactorizationR69.original_chart_regular_factorization
feit_report_type Feit.OddDOriginalRegularPairFactorizationR69.original_chart_regular_factorization
#print Feit.OddDOriginalRegularPairFactorizationR69.original_chart_regular_factorization

run_cmd do
  let env ← getEnv
  let moduleName := `Feit.OddDOriginalRegularPairFactorizationR69
  let some moduleIdx := env.getModuleIdx? moduleName
    | throwError "No actual module owner"
  let mut count : Nat := 0
  for (n,ci) in env.constants.toList do
    if env.getModuleIdxFor? n == some moduleIdx then
      count := count+1
      unless !ci.type.hasSorry && !ci.type.hasSyntheticSorry && !ci.type.hasMVar && !ci.type.hasFVar do
        throwError "Bad unfiltered inventory TYPE {n}"
      let axioms ← Lean.collectAxioms n
      for a in axioms do
        unless #[`propext, `Classical.choice, `Quot.sound].contains a do
          throwError "Unexpected inventory axiom {a} in {n}"
      match ci.value? (allowOpaque := true) with
      | some v =>
        unless !v.hasSorry && !v.hasSyntheticSorry && !v.hasMVar && !v.hasFVar do
          throwError "Bad unfiltered inventory VALUE {n}"
        logInfo m!"FEIT_INVENTORY_VALUE {n} typeSorry=false typeSynthetic=false typeMVar=false typeFVar=false valueSorry=false valueSynthetic=false valueMVar=false valueFVar=false axioms={axioms}"
      | none =>
        match ci with
        | .inductInfo _ | .ctorInfo _ | .recInfo _ =>
          logInfo m!"FEIT_INVENTORY_TYPE_ONLY {n} axioms={axioms}"
        | _ => throwError "Unexpected no-value inventory entry {n}"
  logInfo m!"FEIT_INVENTORY_COUNT {count}"
end Feit.Resume69OddDOriginalRegularPairFactorizationOwnR69
