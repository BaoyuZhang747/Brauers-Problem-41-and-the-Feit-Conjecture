import Mathlib.Init
import Feit.EvenDOriginalDLOperatorR57
import Feit.EvenDOriginalProductTraceR58
import Feit.EvenDOriginalBDRNormalTraceR57

/-! The raw translation action on the SAME constructed varying product locus.
The Input, product model, quotient casts and regularity are derived from the
original data in the result type. No geometry, action, trace or regularity
outcome is supplied. The returned MonoidHom retains the actual action body.
This module does not assert the final original Triality conclusion. -/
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
namespace Feit.TrialityVaryingRawActionR63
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

private theorem normalizesOfInclusionEq
    {k : Type} [Field k]
    {G U : Grp (Over (Spec (CommRingCat.of k)))}
    (i iModel : U ⟶ G) (hi : iModel = i)
    (b : base k ⟶ G.X) (s : U ⟶ U)
    (h : HomogeneousQuotientTranslationsR8.Normalizes k (i := i) b s) :
    HomogeneousQuotientTranslationsR8.Normalizes k (i := iModel) b s :=
  Eq.mpr (congrArg (fun j : U ⟶ G =>
    HomogeneousQuotientTranslationsR8.Normalizes k (i := j) b s) hi) h

/-- Construct the raw action on the exact varying-product geometry from its
original Input and the existing product-geometry hypotheses. -/
def rawAction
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
        (HomogeneousQuotientSkewWordR8.ambientStep k r D.G (Iso.refl D.G) D.psi))) :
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
    (N × L) →* Aut Y1.obj := by
  classical
  intro I skew B1 Q1m W1m iRaw1trace hFactor1trace hSquare1trace hReg1 Y1
  let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
  let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
  let s1raw := HomogeneousLangProductTranslationDataR8.sourceRestriction
    k (Fin (skew.r + 1)) skew.H skew.cH
  let t1component := HomogeneousSkewLangTranslationR8.targetRestriction
    k skew.r skew.H skew.J0 skew.cH skew.c0
  let t1raw := HomogeneousLangProductTranslationDataR8.targetRestriction
    k (Fin (skew.r + 1))
    (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0) t1component
  let hs1raw := HomogeneousLangProductTranslationDataR8.source_normalizes
    k (Fin (skew.r + 1)) (fun _ => skew.G) skew.H skew.i b1raw skew.cH
    (HomogeneousSkewLangTranslationR8.component_normalizes
      k skew.r skew.G skew.H skew.i skew.psi skew.b skew.cH skew.hcH)
  let ht1raw := HomogeneousLangProductTranslationDataR8.target_normalizes
    k (Fin (skew.r + 1)) (fun _ => skew.G)
    (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
    (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0)
    b1raw t1component
    (HomogeneousSkewLangTranslationR8.target_normalizes
      k skew.r skew.G skew.H skew.J0 skew.i skew.j0 skew.psi skew.b
      skew.cH skew.c0 skew.hcH skew.hc0)
  have ha1trace (n : N) : a1raw n ≫ B1.sigma.hom.hom = a1raw n := by
    exact HomogeneousSkewLangTranslationR8.pointTuple_fixed
      k skew.r skew.G skew.psi skew.sigma skew.F skew.hpower (skew.a n) (skew.ha n)
  have hb1trace (l : L) : b1raw l ≫ B1.sigma.hom.hom = b1raw l := by
    exact HomogeneousSkewLangTranslationR8.pointTuple_fixed
      k skew.r skew.G skew.psi skew.sigma skew.F skew.hpower (skew.b l) (skew.hb l)
  have hs1model (l : L) :
      HomogeneousQuotientTranslationsR8.Normalizes k (i := B1.iU ≫ B1.iP)
        (b1raw l) (s1raw l).hom := by
    exact normalizesOfInclusionEq (k := k) iRaw1trace (B1.iU ≫ B1.iP) hFactor1trace
      (b1raw l) (s1raw l).hom (hs1raw l)
  exact
    HomogeneousLangTranslationActionR8.action k (B1.iU ≫ B1.iP) B1.j Q1m skew.RG W1m
      (HomogeneousQuotientIntersectionMapR8.orbit k
        (B1.iU ≫ B1.iP) B1.j Q1m skew.RG W1m)
      (HomogeneousQuotientIntersectionMapR8.orbit_square k
        (B1.iU ≫ B1.iP) B1.j Q1m skew.RG W1m)
      B1.sigma B1.step B1.imageFactorization.symm
      a1raw b1raw s1raw t1raw hs1model ht1raw ha1trace hb1trace

end Feit.TrialityVaryingRawActionR63
