import Mathlib.Init
import Feit.EvenDOriginalDLOperatorR57
import Feit.EvenDOriginalProductTraceR58
import Feit.EvenDOriginalBDRNormalTraceR57

/-! R62 diagnostic only. This is not the original Triality theorem and is
not a mathematical parent. It elaborates the SAME
actual varyingInput producer and varyingProductModel, with the same radical
and intersection quotient casts, native points and induced normalizers.
It stops at raw-action construction, before any Euler trace or BDR call.
Control markers may follow elaborator recovery and never certify a proof.
The small context omits unrelated original character/dual/series/BDR data;
passing here does not prove that the full V32 context will elaborate. -/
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
namespace Feit.Resume62TrialityVaryingRawActionProbe
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open AlgebraicHomogeneousQuotientStatementR8 GeneralReductiveDLSourceR57
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open ClassicalCompactSupportInterfaceR8

-- Compile this literal-only diagnostic elaborator once. Unlike run_tac,
-- each use does not compile a tactic term inside the accumulated proof context.
-- It reads no goal, expression, metavariable, clock, counter or environment.
elab "r62_stage " label:str : tactic => do
  liftM (m := IO) do
    IO.eprintln ("FEIT_R62_RAW_ACTION " ++ label.getString)
    (← IO.getStderr).flush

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

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_R62_RAW_ACTION 00_BEFORE_DIAGNOSTIC_COMMAND"
    (← IO.getStderr).flush

example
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
    (hRadical : IsUnipotentRadical
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (r + 1)) A.P
        (fun a : Fin (r + 1) => (image D a.val).J) A.iU))
    (hPositive : FiniteModelSteinbergR11.Domain K k
      (∏ᶜ fun _ : Fin (r + 1) => D.G)
      (HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (r + 1))
        (fun _ => D.G) (fun _ => D.G)
        (HomogeneousQuotientSkewWordR8.predecessor r)
        (HomogeneousQuotientSkewWordR8.ambientStep k r D.G (Iso.refl D.G) D.psi))) :
    True := by
  classical
  r62_stage "01_BODY_ENTRY"
  let I := EvenDOriginalDLOperatorR57.varyingInput (F := K) (K := k)
    D r F hpower hQuotient hProduct E cU hcU eN eL
  let skew := EvenDTrialityVaryingSkewSourceR55.toSkewData I
  r62_stage "05_ACTUAL_INPUT_AND_SKEW"
  let B1 := @EvenDOriginalProductModelsR58.varyingProductModel
    k (inferInstance : Field k) K (inferInstance : Field K)
    (inferInstance : Fintype K) (inferInstance : Algebra K k)
    D r E.M ell psiM hrestrict F E.sigmaM hpower hpowerM
    E.finiteUpper E.finiteLower A hQuotient hReductive hParabolic hLevi
    hComplete hRadical hPositive
  r62_stage "10_ACTUAL_MODEL"
  let Q1m := EvenDOriginalProductQuotientsR58.radicalQuotient A skew.QG
  let W1m := EvenDOriginalProductQuotientsR58.intersectionQuotient A
    (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (skew.r + 1))
      (fun _ => skew.G) (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
      (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0))
    skew.P
  r62_stage "20_QUOTIENT_CASTS"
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
  r62_stage "25_RAW_POINT_NORMALIZERS"
  let iRaw1trace := HomogeneousQuotientFiniteProductR8.inclusion k
    (Fin (skew.r + 1)) (fun _ => skew.G) skew.H skew.i
  r62_stage "30_RAW_INCLUSION"
  have hFactor1trace : B1.iU ≫ B1.iP = iRaw1trace :=
    EvenDOriginalProductQuotientsR58.product_radical_factor A
  r62_stage "40_FACTOR_EQUALITY"
  have hSquare1trace : iRaw1trace ≫ B1.sigma = B1.step ≫ B1.j :=
    (congrArg (fun i => i ≫ B1.sigma) hFactor1trace).symm.trans B1.imageFactorization.symm
  r62_stage "50_IMAGE_SQUARE"
  have ha1trace (n : N) : a1raw n ≫ B1.sigma.hom.hom = a1raw n := by
    exact HomogeneousSkewLangTranslationR8.pointTuple_fixed
      k skew.r skew.G skew.psi skew.sigma skew.F skew.hpower (skew.a n) (skew.ha n)
  r62_stage "60_UPPER_FIXED"
  have hb1trace (l : L) : b1raw l ≫ B1.sigma.hom.hom = b1raw l := by
    exact HomogeneousSkewLangTranslationR8.pointTuple_fixed
      k skew.r skew.G skew.psi skew.sigma skew.F skew.hpower (skew.b l) (skew.hb l)
  r62_stage "70_LOWER_FIXED"
  have hs1model (l : L) :
      HomogeneousQuotientTranslationsR8.Normalizes k (i := B1.iU ≫ B1.iP)
        (b1raw l) (s1raw l).hom := by
    exact normalizesOfInclusionEq (k := k) iRaw1trace (B1.iU ≫ B1.iP) hFactor1trace
      (b1raw l) (s1raw l).hom (hs1raw l)
  r62_stage "80_MODEL_NORMALIZER"
  have hReg1 := EvenDOriginalProductRegularityR58.regularity A B1.j
    skew.QG skew.RG skew.P B1.sigma B1.step hSquare1trace
    skew.hXft skew.hXqc skew.hXd
  r62_stage "90_REGULARITY_APPLICATION"
  let Y1 := EvenDOriginalBDRNormalTraceR57.modelGeometry
    B1 Q1m skew.RG W1m hReg1.1 hReg1.2.1 hReg1.2.2
  r62_stage "100_MODEL_GEOMETRY"
  let modelActionRaw1 : (N × L) →* Aut Y1.obj :=
    HomogeneousLangTranslationActionR8.action k (B1.iU ≫ B1.iP) B1.j Q1m skew.RG W1m
      (HomogeneousQuotientIntersectionMapR8.orbit k
        (B1.iU ≫ B1.iP) B1.j Q1m skew.RG W1m)
      (HomogeneousQuotientIntersectionMapR8.orbit_square k
        (B1.iU ≫ B1.iP) B1.j Q1m skew.RG W1m)
      B1.sigma B1.step B1.imageFactorization.symm
      a1raw b1raw s1raw t1raw hs1model ht1raw ha1trace hb1trace
  r62_stage "110_RAW_ACTION_CONSTRUCTED_CONTROL_REACHED"
  exact True.intro

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_R62_RAW_ACTION 120_COMMAND_PROCESSED_RECOVERY_POSSIBLE"
    (← IO.getStderr).flush

end Feit.Resume62TrialityVaryingRawActionProbe
