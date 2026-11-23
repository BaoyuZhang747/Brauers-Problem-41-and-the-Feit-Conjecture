import Mathlib.Lean.Elab.Term
import Feit.TrialityVaryingModelEulerTraceR68
import Feit.TrialityVaryingCertificatesR63
import Feit.TrialityVaryingTargetInclusionR69
import Feit.TrialityOriginalLowerForwardR66
import Feit.TrialityOriginalRawCoordinatesR66
import Feit.TrialityOriginalTerminalFModelR58
import Feit.EvenDOriginalLeviRadicalActionR57

/-! The varying Euler comparison at the SAME original geometric datum d.
The original raw upper/lower coordinates and both forward point equations are
constructed here. The only inclusion identification is the original Levi
square; no forward-point, action, trace or radical conclusion is assumed.
The constant chosenScheme and final hRadical/ordinary assembly stay separate. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalVaryingEulerR69
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 CyclicAutomorphismAmbient CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalLowerR47
open TrialityOriginalGeometricPacketR57 TrialityOriginalTerminalFModelR58
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open GeneralReductiveDLSourceR57 ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance
local instance rawFinite {S : Type} [Group S] [Fintype S]
    (psi : MulAut S) (E : Subgroup (Ambient psi ⧸ normal psi))
    (u : actualUpper (normal psi) E) :
    Finite ((actualNormal (normal psi) E) ⋊[action (normal psi) E u]
      (complement (normal psi) E u)) :=
  Finite.of_equiv ((actualNormal (normal psi) E) × complement (normal psi) E u)
    SemidirectProduct.equivProd.symm

-- Exact private name positively observed in the accepted R63 inventory.
local macro "cachedNormalizesInclusionR69"
    kArg:term:max fieldArg:term:max groupArg:term:max sourceArg:term:max
    rawArg:term:max modelArg:term:max equalityArg:term:max
    pointArg:term:max actionArg:term:max proofArg:term:max : term => do
  let provider := Lean.mkCIdent (Lean.mkPrivateNameCore `Feit.TrialityVaryingCertificatesR63
    `Feit.TrialityVaryingCertificatesR63.normalizesOfInclusionEq)
  `(@$provider:ident $kArg $fieldArg $groupArg $sourceArg
    $rawArg $modelArg $equalityArg $pointArg $actionArg $proofArg)

-- Read-only fixed stderr frontiers; neither wrapper inspects/reduces the Expr.
set_option stderrAsMessages false
syntax (name := traceFrontierR69) "trace_frontier_r69% " term : term
syntax (name := pointwiseFrontierR69) "pointwise_frontier_r69% " term : term

@[term_elab traceFrontierR69]
private def elabTraceFrontierR69 : Lean.Elab.Term.TermElab := fun stx expectedType? => do
  liftM (m := IO) do
    IO.eprintln "FEIT_R69_TRACE_ENTER"
    (← IO.getStderr).flush
  let value ← Lean.Elab.Term.elabTerm stx[1] expectedType?
  liftM (m := IO) do
    IO.eprintln "FEIT_R69_TRACE_RETURN"
    (← IO.getStderr).flush
  return value

@[term_elab pointwiseFrontierR69]
private def elabPointwiseFrontierR69 : Lean.Elab.Term.TermElab := fun stx expectedType? => do
  let value ← Lean.Elab.Term.elabTerm stx[1] expectedType?
  liftM (m := IO) do
    IO.eprintln "FEIT_R69_POINTWISE_RETURN"
    (← IO.getStderr).flush
  return value

-- Two nested read-only frontiers at the existing hcUModel expression.
syntax (name := hcuHomFrontierR69) "hcu_hom_frontier_r69% " term : term
syntax (name := hcuLowerFrontierR69) "hcu_lower_frontier_r69% " term : term

@[term_elab hcuHomFrontierR69]
private def elabHcuHomFrontierR69 : Lean.Elab.Term.TermElab := fun stx expectedType? => do
  liftM (m := IO) do
    IO.eprintln "FEIT_R69_HCU_HOM_ENTER"
    (← IO.getStderr).flush
  let value ← Lean.Elab.Term.elabTerm stx[1] expectedType?
  liftM (m := IO) do
    IO.eprintln "FEIT_R69_HCU_HOM_RETURN"
    (← IO.getStderr).flush
  return value

@[term_elab hcuLowerFrontierR69]
private def elabHcuLowerFrontierR69 : Lean.Elab.Term.TermElab := fun stx expectedType? => do
  liftM (m := IO) do
    IO.eprintln "FEIT_R69_HCU_LOWER_ENTER"
    (← IO.getStderr).flush
  let value ← Lean.Elab.Term.elabTerm stx[1] expectedType?
  liftM (m := IO) do
    IO.eprintln "FEIT_R69_HCU_LOWER_RETURN"
    (← IO.getStderr).flush
  return value

/-- Evaluation of the SAME fixed cohomology representation under composition. -/
private theorem trace_at_of_composition
    {k : Type} [Field k] {p : ℕ}
    {C : PublishedCompactSupport k p} {X : Geometry k} {ell : CoefficientPrime p}
    {A B : Type} [Group A] [Group B]
    {a : B →* Aut X.obj} {e : A →* B} {f : A → ℂ}
    (h : f = eulerTrace C X ell (a.comp e)) (x : A) :
    f x = eulerTrace C X ell a (e x) := by
  exact congrFun h x

/-- Original pointwise varying trace, with the actual forward coordinates derived.
Its explicit proposition is checked independently by the fresh executable audit. -/
theorem original_varying_trace
    (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
    (D0 : Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (E0 : ParabolicData (F := K) D0 F hQuotient)
    (sigma : End D0.G) (tauL : End E0.M) (iLevi : E0.M ⟶ D0.G)
    (hLeviSquare : iLevi = E0.iM ≫ E0.iP)
    (hFL : E0.sigmaM ≫ iLevi = iLevi ≫ F)
    (y0 : fixedPoints k F) (m : ℕ) (hroot : sigma ^ m = F)
    (hDomainG : FiniteModelSteinbergR11.Domain K k D0.G sigma)
    [Fintype (fixedPoints k F)] [Finite (fixedPoints k E0.sigmaM)]
    (H : Subgroup (Ambient (fixedAut k D0.G K sigma F
      (commute_of_power k D0.G sigma F m hroot) hDomainG)))
    (theta : Irr (fixedPoints k E0.sigmaM))
    (d : OriginalGeometricData k D0.G E0.M iLevi sigma F E0.sigmaM tauL hFL y0
      (fixedAut k D0.G K sigma F (commute_of_power k D0.G sigma F m hroot) hDomainG)
      H theta m)
    {p : ℕ} [CharP k p] (hp : p.Prime)
    (C : PublishedCompactSupport k p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (ell : CoefficientPrime p) :
    let a0 := fixedAut k D0.G K sigma F
      (commute_of_power k D0.G sigma F m hroot) hDomainG
    let E : Subgroup (Ambient a0 ⧸ normal a0) := ⊤
    let psiD := TrialityOriginalGeometricActionR57.correctedEnd (hroot := hroot) d
    let Dd := withEnd D0 psiD
    let Ed := parabolicWithEnd D0 F hQuotient E0 psiD
    let psiL := innerEnd k E0.M d.b.val * tauL
    ∀ (hpower : psiD ^ (m - 1 + 1) = F)
      (hrestrict : psiL ≫ iLevi = iLevi ≫ psiD)
      (hpowerL : psiL ^ (m - 1 + 1) = E0.sigmaM)
      (Avary : EvenDOriginalProductModelsR58.ImageParabolics
        Dd (Fin (m - 1 + 1)) (fun a => a.val) E0.M iLevi)
      (hProdReductive : Reductive k (∏ᶜ fun _ : Fin (m - 1 + 1) => Dd.G))
      (hVaryParabolic : ConnectedGroupVariety k (∏ᶜ Avary.P))
      (hProdLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (m - 1 + 1) => E0.M))
      (hVaryComplete : CompleteQuotient
        (EvenDOriginalProductModelsR58.parabolicQuotient Avary hQuotient).quotient)
      (hVaryRadical : IsUnipotentRadical
        (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
          Avary.P (fun a : Fin (m - 1 + 1) => (image Dd a.val).J) Avary.iU))
      (hProdPositive : FiniteModelSteinbergR11.Domain K k
        (∏ᶜ fun _ : Fin (m - 1 + 1) => Dd.G)
        (HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (m - 1 + 1))
          (fun _ => Dd.G) (fun _ => Dd.G)
          (HomogeneousQuotientSkewWordR8.predecessor (m - 1))
          (HomogeneousQuotientSkewWordR8.ambientStep
            k (m - 1) Dd.G (Iso.refl Dd.G) Dd.psi))),
    let cU := EvenDOriginalLeviRadicalActionR57.leviRadical
      (F := K) (K := k) Dd F hQuotient Ed
    let hcU := EvenDOriginalLeviRadicalActionR57.leviRadical_normalizes
      (F := K) (K := k) Dd F hQuotient Ed
    let I := EvenDOriginalDLOperatorR57.varyingInput (F := K) (K := k)
      Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU
      (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper)
      (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower)
    let skew := EvenDTrialityVaryingSkewSourceR55.toSkewData I
    let B1 := @EvenDOriginalProductModelsR58.varyingProductModel
      k (inferInstance : Field k) K (inferInstance : Field K)
      (inferInstance : Fintype K) (inferInstance : Algebra K k)
      Dd (m - 1) Ed.M iLevi psiL hrestrict F Ed.sigmaM hpower hpowerL
      Ed.finiteUpper Ed.finiteLower
      Avary hQuotient hProdReductive hVaryParabolic hProdLevi hVaryComplete
      hVaryRadical hProdPositive
    let eN1 : _ ≃* fixedPoints k B1.sigma :=
      TrialityOriginalRawCoordinatesR66.rawUpperEquiv (hroot := hroot) d
    let eL1 : _ ≃* fixedPoints k B1.sigmaM := TrialityOriginalRawCoordinatesR66.rawLowerEquiv (hroot := hroot) d
    let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
    let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
    let hUpper1trace : ∀ n, (eN1 n).val = a1raw n := by
      intro n
      rfl
    let lowerProductIncl := HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (m - 1 + 1)) (fun _ => D0.G) (fun _ => E0.M) (fun _ => iLevi)
    let hFactor1 : B1.iM ≫ B1.iP = lowerProductIncl :=
      EvenDOriginalProductQuotientsR58.product_levi_factor Avary
    let hLower1 : ∀ l,
        EvenDOriginalBDRNormalTraceR57.lowerPoint B1 (eL1 l) = b1raw l := by
      intro l
      calc
        _ = (eL1 l).val ≫ (B1.iM ≫ B1.iP).hom.hom := rfl
        _ = (eL1 l).val ≫ lowerProductIncl.hom.hom :=
          congrArg (fun f : B1.M ⟶ B1.G => (eL1 l).val ≫ f.hom.hom) hFactor1
        _ = HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) D0.G psiD
            (pointMap k iLevi
              (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
                a0 H E d.data.upper d.data.upper_mem d.data.lower l).val) :=
          TrialityOriginalLowerForwardR66.lower_inclusion_tuple (hroot := hroot) d hrestrict l
        _ = b1raw l := by
          change HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) D0.G psiD
              (pointMap k iLevi
                (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
                  a0 H E d.data.upper d.data.upper_mem d.data.lower l).val) =
            HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) D0.G psiD
              (pointMap k (E0.iM ≫ E0.iP)
                (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
                  a0 H E d.data.upper d.data.upper_mem d.data.lower l).val)
          exact congrArg (fun f : E0.M ⟶ D0.G =>
            HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) D0.G psiD
              (pointMap k f
                (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
                  a0 H E d.data.upper d.data.upper_mem d.data.lower l).val)) hLeviSquare
    let Q1m := EvenDOriginalProductQuotientsR58.radicalQuotient Avary skew.QG
    let W1m := EvenDOriginalProductQuotientsR58.intersectionQuotient Avary
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (skew.r + 1))
        (fun _ => skew.G) (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
        (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0))
      skew.P
    let iRaw1trace := HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (skew.r + 1)) (fun _ => skew.G) skew.H skew.i
    let hFactor1trace : B1.iU ≫ B1.iP = iRaw1trace :=
      EvenDOriginalProductQuotientsR58.product_radical_factor Avary
    let hSquare1trace : iRaw1trace ≫ B1.sigma = B1.step ≫ B1.j :=
      (congrArg (fun i => i ≫ B1.sigma) hFactor1trace).symm.trans B1.imageFactorization.symm
    let hReg1 := EvenDOriginalProductRegularityR58.regularity Avary B1.j
      skew.QG skew.RG skew.P B1.sigma B1.step hSquare1trace
      skew.hXft skew.hXqc skew.hXd
    let Y1 := EvenDOriginalBDRNormalTraceR57.modelGeometry
      B1 Q1m skew.RG W1m hReg1.1 hReg1.2.1 hReg1.2.2
    let s1raw : _ → Aut B1.U := HomogeneousLangProductTranslationDataR8.sourceRestriction
      k (Fin (skew.r + 1)) skew.H skew.cH
    let t1component := HomogeneousSkewLangTranslationR8.targetRestriction
      k skew.r skew.H skew.J0 skew.cH skew.c0
    let t1raw := HomogeneousLangProductTranslationDataR8.targetRestriction
      k (Fin (skew.r + 1))
      (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0) t1component
    let cUModel := fun z : fixedPoints k B1.sigmaM => s1raw (eL1.symm z)
    let cJModel := fun z : fixedPoints k B1.sigmaM => t1raw (eL1.symm z)
    let cert := TrialityVaryingCertificatesR63.certificates K k Dd (m - 1) F hpower
      hQuotient hProduct Ed cU hcU (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper) (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv a0 H E d.data.upper d.data.upper_mem d.data.lower) iLevi psiL hrestrict hpowerL Avary
      hProdReductive hVaryParabolic hProdLevi hVaryComplete hVaryRadical hProdPositive
    let ht1raw : ∀ l, HomogeneousQuotientTranslationsR8.Normalizes k
        (i := B1.j) (b1raw l) (t1raw l).hom :=
      let hRaw := HomogeneousLangProductTranslationDataR8.target_normalizes
        k (Fin (skew.r + 1)) (fun _ => skew.G)
        (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
        (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0)
        b1raw t1component
        (HomogeneousSkewLangTranslationR8.target_normalizes
          k skew.r skew.G skew.H skew.J0 skew.i skew.j0 skew.psi skew.b
          skew.cH skew.c0 skew.hcH skew.hc0)
      fun l =>
        (@TrialityVaryingTargetInclusionR69.normalizes_target_iff
          k K (inferInstance : Field k) (inferInstance : Field K)
          (inferInstance : Fintype K) (inferInstance : Algebra K k)
          Dd (m - 1) Ed.M iLevi psiL hrestrict F Ed.sigmaM hpower hpowerL
          Ed.finiteUpper Ed.finiteLower Avary hQuotient
          hProdReductive hVaryParabolic hProdLevi hVaryComplete
          hVaryRadical hProdPositive (b1raw l) (t1raw l).hom).mp (hRaw l)
    let hcUModel : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B1.iU ≫ B1.iP) (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z)
      (cUModel z).hom :=
      fun z => Eq.mpr
        (congrArg (fun x : base k ⟶ B1.G.X =>
          HomogeneousQuotientTranslationsR8.Normalizes k
            (i := B1.iU ≫ B1.iP) x
              (hcu_hom_frontier_r69% ((s1raw (hcu_lower_frontier_r69% (eL1.symm z))).hom)))
          ((congrArg (EvenDOriginalBDRNormalTraceR57.lowerPoint B1)
            (eL1.apply_symm_apply z)).symm.trans (hLower1 (eL1.symm z))))
        (cachedNormalizesInclusionR69 k (inferInstance : Field k) B1.G B1.U
          iRaw1trace (B1.iU ≫ B1.iP) hFactor1trace
          (b1raw (eL1.symm z)) (s1raw (eL1.symm z)).hom
          (HomogeneousLangProductTranslationDataR8.source_normalizes
            k (Fin (skew.r + 1)) (fun _ => skew.G) skew.H skew.i b1raw skew.cH
            (HomogeneousSkewLangTranslationR8.component_normalizes
              k skew.r skew.G skew.H skew.i skew.psi skew.b skew.cH skew.hcH)
            (eL1.symm z)))
    let hcJModel : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B1.j) (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z)
      (cJModel z).hom :=
      fun z => Eq.mpr
        (congrArg (fun x : base k ⟶ B1.G.X =>
          HomogeneousQuotientTranslationsR8.Normalizes k
            (i := B1.j) x (t1raw (eL1.symm z)).hom)
          ((congrArg (EvenDOriginalBDRNormalTraceR57.lowerPoint B1)
            (eL1.apply_symm_apply z)).symm.trans (hLower1 (eL1.symm z))))
        (ht1raw (eL1.symm z))
    ∀ n l,
    eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).source ell
      (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction (n, l) =
    eulerTrace C Y1 ell
      (EvenDOriginalBDRNormalTraceR57.modelAction B1 Q1m skew.RG W1m
        cUModel cJModel hcUModel hcJModel) (eN1 n, eL1 l) :=
    let a0 := fixedAut k D0.G K sigma F
      (commute_of_power k D0.G sigma F m hroot) hDomainG
    let E : Subgroup (Ambient a0 ⧸ normal a0) := ⊤
    let psiD := TrialityOriginalGeometricActionR57.correctedEnd (hroot := hroot) d
    let Dd := withEnd D0 psiD
    let Ed := parabolicWithEnd D0 F hQuotient E0 psiD
    let psiL := innerEnd k E0.M d.b.val * tauL
    fun (hpower : psiD ^ (m - 1 + 1) = F)
      (hrestrict : psiL ≫ iLevi = iLevi ≫ psiD)
      (hpowerL : psiL ^ (m - 1 + 1) = E0.sigmaM)
      (Avary : EvenDOriginalProductModelsR58.ImageParabolics
        Dd (Fin (m - 1 + 1)) (fun a => a.val) E0.M iLevi)
      (hProdReductive : Reductive k (∏ᶜ fun _ : Fin (m - 1 + 1) => Dd.G))
      (hVaryParabolic : ConnectedGroupVariety k (∏ᶜ Avary.P))
      (hProdLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (m - 1 + 1) => E0.M))
      (hVaryComplete : CompleteQuotient
        (EvenDOriginalProductModelsR58.parabolicQuotient Avary hQuotient).quotient)
      (hVaryRadical : IsUnipotentRadical
        (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
          Avary.P (fun a : Fin (m - 1 + 1) => (image Dd a.val).J) Avary.iU))
      (hProdPositive : FiniteModelSteinbergR11.Domain K k
        (∏ᶜ fun _ : Fin (m - 1 + 1) => Dd.G)
        (HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (m - 1 + 1))
          (fun _ => Dd.G) (fun _ => Dd.G)
          (HomogeneousQuotientSkewWordR8.predecessor (m - 1))
          (HomogeneousQuotientSkewWordR8.ambientStep
            k (m - 1) Dd.G (Iso.refl Dd.G) Dd.psi))) =>
    let cU := EvenDOriginalLeviRadicalActionR57.leviRadical
      (F := K) (K := k) Dd F hQuotient Ed
    let hcU := EvenDOriginalLeviRadicalActionR57.leviRadical_normalizes
      (F := K) (K := k) Dd F hQuotient Ed
    let I := EvenDOriginalDLOperatorR57.varyingInput (F := K) (K := k)
      Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU
      (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper)
      (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower)
    let skew := EvenDTrialityVaryingSkewSourceR55.toSkewData I
    let B1 := @EvenDOriginalProductModelsR58.varyingProductModel
      k (inferInstance : Field k) K (inferInstance : Field K)
      (inferInstance : Fintype K) (inferInstance : Algebra K k)
      Dd (m - 1) Ed.M iLevi psiL hrestrict F Ed.sigmaM hpower hpowerL
      Ed.finiteUpper Ed.finiteLower
      Avary hQuotient hProdReductive hVaryParabolic hProdLevi hVaryComplete
      hVaryRadical hProdPositive
    let eN1 : _ ≃* fixedPoints k B1.sigma :=
      TrialityOriginalRawCoordinatesR66.rawUpperEquiv (hroot := hroot) d
    let eL1 : _ ≃* fixedPoints k B1.sigmaM := TrialityOriginalRawCoordinatesR66.rawLowerEquiv (hroot := hroot) d
    let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
    let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
    let hUpper1trace : ∀ n, (eN1 n).val = a1raw n := by
      intro n
      rfl
    let lowerProductIncl := HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (m - 1 + 1)) (fun _ => D0.G) (fun _ => E0.M) (fun _ => iLevi)
    let hFactor1 : B1.iM ≫ B1.iP = lowerProductIncl :=
      EvenDOriginalProductQuotientsR58.product_levi_factor Avary
    let hLower1 : ∀ l,
        EvenDOriginalBDRNormalTraceR57.lowerPoint B1 (eL1 l) = b1raw l := by
      intro l
      calc
        _ = (eL1 l).val ≫ (B1.iM ≫ B1.iP).hom.hom := rfl
        _ = (eL1 l).val ≫ lowerProductIncl.hom.hom :=
          congrArg (fun f : B1.M ⟶ B1.G => (eL1 l).val ≫ f.hom.hom) hFactor1
        _ = HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) D0.G psiD
            (pointMap k iLevi
              (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
                a0 H E d.data.upper d.data.upper_mem d.data.lower l).val) :=
          TrialityOriginalLowerForwardR66.lower_inclusion_tuple (hroot := hroot) d hrestrict l
        _ = b1raw l := by
          change HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) D0.G psiD
              (pointMap k iLevi
                (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
                  a0 H E d.data.upper d.data.upper_mem d.data.lower l).val) =
            HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) D0.G psiD
              (pointMap k (E0.iM ≫ E0.iP)
                (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
                  a0 H E d.data.upper d.data.upper_mem d.data.lower l).val)
          exact congrArg (fun f : E0.M ⟶ D0.G =>
            HomogeneousSkewLangTranslationR8.pointTuple k (m - 1) D0.G psiD
              (pointMap k f
                (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
                  a0 H E d.data.upper d.data.upper_mem d.data.lower l).val)) hLeviSquare
    let hTrace := trace_frontier_r69% (TrialityVaryingModelEulerTraceR68.model_euler_trace
      K k Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU
      (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper)
      (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower)
      iLevi psiL hrestrict hpowerL Avary hProdReductive hVaryParabolic
      hProdLevi hVaryComplete hVaryRadical hProdPositive hp C hSupport hIso ell
      eN1 eL1 hUpper1trace hLower1)
    let pointwise := pointwise_frontier_r69% (fun n l => trace_at_of_composition hTrace (n, l))
    pointwise

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_R69_AFTER_PUBLIC_COMMAND"
    (← IO.getStderr).flush

end Feit.TrialityOriginalVaryingEulerR69
