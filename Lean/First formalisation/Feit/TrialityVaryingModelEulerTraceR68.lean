import Mathlib.Init
import Feit.TrialityVaryingRawTraceR63
import Feit.TrialityVaryingActionReindexR63

/-! Euler comparison for the SAME constructed varying product model.
Both trace comparison and action reindexing are obtained from their cached R63
providers. The coordinate maps and forward point identities are structural
inputs; no trace equality, action equality, or radical conclusion is assumed.
The original chosen-scheme specialization is a separate application. -/
noncomputable section
set_option Elab.async false
set_option stderrAsMessages false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option pp.maxSteps 1000
set_option pp.deepTerms false
set_option pp.deepTerms.threshold 8
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityVaryingModelEulerTraceR68
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open AlgebraicHomogeneousQuotientStatementR8 GeneralReductiveDLSourceR57
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open ClassicalCompactSupportInterfaceR8

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

/-- The original comparison Euler function equals the Euler function of the
constructed product-model action pulled back along the SAME finite coordinates. -/
theorem model_euler_trace
    (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k]
    (D : Data k) (r : ℕ) (F : End D.G)
    (hpower : D.psi ^ (r + 1) = F)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (E : ParabolicData (F := K) D F hQuotient)
    (cU : fixedPoints k E.sigmaM → Aut D.U)
    (hcU : ∀ l, HomogeneousQuotientTranslationsR8.Normalizes k (i := D.i)
      (EvenDOriginalDLOrdinaryR57.lowerPoint D F hQuotient E l) (cU l).hom)
    {N L : Type} [Group N] [Group L]
    (eN : N ≃* fixedPoints k F) (eL : L ≃* fixedPoints k E.sigmaM)
    (ell : E.M ⟶ D.G) (psiM : End E.M)
    (hrestrict : psiM ≫ ell = ell ≫ D.psi)
    (hpowerM : psiM ^ (r + 1) = E.sigmaM)
    (A : EvenDOriginalProductModelsR58.ImageParabolics
      D (Fin (r + 1)) (fun a => a.val) E.M ell)
    (hReductive : Reductive k (∏ᶜ fun _ : Fin (r + 1) => D.G))
    (hParabolic : ConnectedGroupVariety k (∏ᶜ A.P))
    (hLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (r + 1) => E.M))
    (hComplete : CompleteQuotient
      (EvenDOriginalProductModelsR58.parabolicQuotient A hQuotient).quotient)
    (hUnipotentRadical : IsUnipotentRadical
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (r + 1)) A.P
        (fun a : Fin (r + 1) => (image D a.val).J) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain K k
      (∏ᶜ fun _ : Fin (r + 1) => D.G)
      (HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (r + 1))
        (fun _ => D.G) (fun _ => D.G)
        (HomogeneousQuotientSkewWordR8.predecessor r)
        (HomogeneousQuotientSkewWordR8.ambientStep k r D.G (Iso.refl D.G) D.psi)))
    [IsAlgClosed k] {p : ℕ} [CharP k p]
    (hp : p.Prime) (C : PublishedCompactSupport k p)
    (hSupport : SupportInput C) (hIso : IsomorphismTransportInput C)
    (qell : CoefficientPrime p) :
    let I := EvenDOriginalDLOperatorR57.varyingInput (F := K) (K := k)
      D r F hpower hQuotient hProduct E cU hcU eN eL
    let skew := EvenDTrialityVaryingSkewSourceR55.toSkewData I
    let B1 := @EvenDOriginalProductModelsR58.varyingProductModel
      k (inferInstance : Field k) K (inferInstance : Field K)
      (inferInstance : Fintype K) (inferInstance : Algebra K k)
      D r E.M ell psiM hrestrict F E.sigmaM hpower hpowerM
      E.finiteUpper E.finiteLower A hQuotient hReductive hParabolic hLevi
      hComplete hUnipotentRadical hPositive
    let Q1m := EvenDOriginalProductQuotientsR58.radicalQuotient A skew.QG
    let W1m := EvenDOriginalProductQuotientsR58.intersectionQuotient A
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (skew.r + 1))
        (fun _ => skew.G) (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
        (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0))
      skew.P
    let iRaw1trace := HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (skew.r + 1)) (fun _ => skew.G) skew.H skew.i
    let hFactor1trace : B1.iU ≫ B1.iP = iRaw1trace :=
      EvenDOriginalProductQuotientsR58.product_radical_factor A
    let hSquare1trace : iRaw1trace ≫ B1.sigma = B1.step ≫ B1.j :=
      (congrArg (fun i => i ≫ B1.sigma) hFactor1trace).symm.trans B1.imageFactorization.symm
    let hReg1 := EvenDOriginalProductRegularityR58.regularity A B1.j
      skew.QG skew.RG skew.P B1.sigma B1.step hSquare1trace
      skew.hXft skew.hXqc skew.hXd
    let Y1 := EvenDOriginalBDRNormalTraceR57.modelGeometry
      B1 Q1m skew.RG W1m hReg1.1 hReg1.2.1 hReg1.2.2
    let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
    let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
    let s1raw := HomogeneousLangProductTranslationDataR8.sourceRestriction
      k (Fin (skew.r + 1)) skew.H skew.cH
    let t1component := HomogeneousSkewLangTranslationR8.targetRestriction
      k skew.r skew.H skew.J0 skew.cH skew.c0
    let t1raw := HomogeneousLangProductTranslationDataR8.targetRestriction
      k (Fin (skew.r + 1))
      (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0) t1component
    ∀ (eU : N ≃* fixedPoints k B1.sigma)
      (eM : L ≃* fixedPoints k B1.sigmaM)
      (hUpper : ∀ n, (eU n).val = a1raw n)
      (hLower : ∀ l, EvenDOriginalBDRNormalTraceR57.lowerPoint B1 (eM l) = b1raw l),
    let cUModel := fun z : fixedPoints k B1.sigmaM => s1raw (eM.symm z)
    let cJModel := fun z : fixedPoints k B1.sigmaM => t1raw (eM.symm z)
    let cert := TrialityVaryingCertificatesR63.certificates K k D r F hpower
      hQuotient hProduct E cU hcU eN eL ell psiM hrestrict hpowerM A
      hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive
    let ht1raw := HomogeneousLangProductTranslationDataR8.target_normalizes
      k (Fin (skew.r + 1)) (fun _ => skew.G)
      (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
      (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0)
      b1raw t1component
      (HomogeneousSkewLangTranslationR8.target_normalizes
        k skew.r skew.G skew.H skew.J0 skew.i skew.j0 skew.psi skew.b
        skew.cH skew.c0 skew.hcH skew.hc0)
    let hcUModel : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B1.iU ≫ B1.iP) (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z)
      (cUModel z).hom :=
      fun z => Eq.mpr
        (congrArg (fun x : base k ⟶ B1.G.X =>
          HomogeneousQuotientTranslationsR8.Normalizes k
            (i := B1.iU ≫ B1.iP) x (s1raw (eM.symm z)).hom)
          ((congrArg (EvenDOriginalBDRNormalTraceR57.lowerPoint B1)
            (eM.apply_symm_apply z)).symm.trans (hLower (eM.symm z))))
        (cert.2.2.2 (eM.symm z))
    let hcJModel : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B1.j) (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z)
      (cJModel z).hom :=
      fun z => Eq.mpr
        (congrArg (fun x : base k ⟶ B1.G.X =>
          HomogeneousQuotientTranslationsR8.Normalizes k
            (i := B1.j) x (t1raw (eM.symm z)).hom)
          ((congrArg (EvenDOriginalBDRNormalTraceR57.lowerPoint B1)
            (eM.apply_symm_apply z)).symm.trans (hLower (eM.symm z))))
        (ht1raw (eM.symm z))
    eulerTrace C (TrialityOriginalSkewSourceR50.comparisonData skew).source qell
      (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction =
    eulerTrace C Y1 qell
      ((EvenDOriginalBDRNormalTraceR57.modelAction B1 Q1m skew.RG W1m
        cUModel cJModel hcUModel hcJModel).comp (eU.prodCongr eM).toMonoidHom) := by
  classical
  intro I skew B1 Q1m W1m iRaw1trace hFactor1trace hSquare1trace hReg1 Y1
    a1raw b1raw s1raw t1component t1raw eU eM hUpper hLower
    cUModel cJModel cert ht1raw hcUModel hcJModel
  have hTrace := TrialityVaryingRawTraceR63.euler_trace K k D r F hpower
    hQuotient hProduct E cU hcU eN eL ell psiM hrestrict hpowerM A
    hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive
    hp C hSupport hIso qell
  have hAction := TrialityVaryingActionReindexR63.action_reindex K k D r F hpower
    hQuotient hProduct E cU hcU eN eL ell psiM hrestrict hpowerM A
    hReductive hParabolic hLevi hComplete hUnipotentRadical hPositive
    eU eM hUpper hLower
  exact Eq.trans hTrace.symm
    (congrArg (fun a : (N × L) →* Aut Y1.obj => eulerTrace C Y1 qell a) hAction)

end Feit.TrialityVaryingModelEulerTraceR68
