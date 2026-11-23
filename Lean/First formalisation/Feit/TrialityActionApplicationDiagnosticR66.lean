import Mathlib.Init
import Feit.TrialityVaryingActionReindexR63
import Feit.TrialityVaryingRawActionOnLocusR66
import Feit.TrialityOriginalGeometricCoordinatesR58
import Feit.TrialityOriginalTerminalFModelR58
import Feit.EvenDOriginalLeviRadicalActionR57

/-! Diagnostic specialization only. The already chosen OriginalGeometricData is
an explicit diagnostic input. Both product constructors and the original
B0-coordinate-to-B1 alias conversions are retained. The four point/normalizer
facts are diagnostic premises already derived by the original caller.
This does not construct the original geometric packet or assert the original
Triality conclusion. One passed helper application supplies the returned Eq.
-/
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
namespace Feit.TrialityActionApplicationDiagnosticR66
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 CyclicAutomorphismAmbient CharacterExtensions
open TrialityCoprimeOriginalComplementR45 TrialityCoprimeOriginalLowerR47
open TrialityOriginalGeometricPacketR57 TrialityOriginalTerminalFModelR58
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57
open GeneralReductiveDLSourceR57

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

-- Scalar sampling only; no reset, normalization, expression printing or recovery.
elab "actionCostR66 " label:str : tactic => do
  let hbCtx ← readThe Lean.Core.Context
  let hbNow ← IO.getNumHeartbeats
  let used := hbNow - hbCtx.initHeartbeats
  let remaining := hbCtx.maxHeartbeats - used
  liftM (m := IO) do
    let ms ← IO.monoMsNow
    IO.eprintln s!"FEIT_ACTION_COST {label.getString} raw_init={hbCtx.initHeartbeats} raw_used={used} raw_max={hbCtx.maxHeartbeats} raw_remaining={remaining} mono_ms={ms}"
    (← IO.getStderr).flush

/-- A result-bearing diagnostic with the literal original coordinate aliases. -/
theorem action_specialization
    (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
    (D0 : Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (E0 : ParabolicData (F := K) D0 F hQuotient)
    (sigma : End D0.G) (tauL : End E0.M) (iLevi : E0.M ⟶ D0.G)
    (hFL : E0.sigmaM ≫ iLevi = iLevi ≫ F)
    (y0 : fixedPoints k F) (m : ℕ) (hroot : sigma ^ m = F)
    (hDomainG : FiniteModelSteinbergR11.Domain K k D0.G sigma)
    [Fintype (fixedPoints k F)] [Finite (fixedPoints k E0.sigmaM)]
    (H : Subgroup (Ambient (fixedAut k D0.G K sigma F
      (commute_of_power k D0.G sigma F m hroot) hDomainG)))
    (theta : Irr (fixedPoints k E0.sigmaM))
    (d : OriginalGeometricData k D0.G E0.M iLevi sigma F E0.sigmaM tauL hFL y0
      (fixedAut k D0.G K sigma F (commute_of_power k D0.G sigma F m hroot) hDomainG)
      H theta m) :
    let a0 := fixedAut k D0.G K sigma F
      (commute_of_power k D0.G sigma F m hroot) hDomainG
    let E : Subgroup (Ambient a0 ⧸ normal a0) := ⊤
    let am := action (normal a0) E d.data.upper
    let bm := lowerAction (normal a0) H E d.data.upper d.data.upper_mem
    let hbm := lowerAction_val (normal a0) H E d.data.upper d.data.upper_mem
    let Nm := EvenDOriginalAmbientFibreR44.normal am
    let Hm := EvenDOriginalAmbientFibreR44.lower am
      (actualTorus (normal a0) H E) bm hbm
    let psiD := TrialityOriginalGeometricActionR57.correctedEnd (hroot := hroot) d
    let Dd := withEnd D0 psiD
    let Ed := parabolicWithEnd D0 F hQuotient E0 psiD
    let psiL := innerEnd k E0.M d.b.val * tauL
    ∀ (hpower : psiD ^ (m - 1 + 1) = F)
      (hrestrict : psiL ≫ iLevi = iLevi ≫ psiD)
      (hpowerL : psiL ^ (m - 1 + 1) = E0.sigmaM)
      (Aconst : EvenDOriginalProductModelsR58.ImageParabolics
        Dd (Fin (m - 1 + 1)) (fun _ => 0) E0.M iLevi)
      (Avary : EvenDOriginalProductModelsR58.ImageParabolics
        Dd (Fin (m - 1 + 1)) (fun a => a.val) E0.M iLevi)
      (hProdReductive : Reductive k (∏ᶜ fun _ : Fin (m - 1 + 1) => Dd.G))
      (hConstParabolic : ConnectedGroupVariety k (∏ᶜ Aconst.P))
      (hVaryParabolic : ConnectedGroupVariety k (∏ᶜ Avary.P))
      (hProdLevi : ConnectedGroupVariety k (∏ᶜ fun _ : Fin (m - 1 + 1) => E0.M))
      (hConstComplete : CompleteQuotient
        (EvenDOriginalProductModelsR58.parabolicQuotient Aconst hQuotient).quotient)
      (hVaryComplete : CompleteQuotient
        (EvenDOriginalProductModelsR58.parabolicQuotient Avary hQuotient).quotient)
      (hConstRadical : IsUnipotentRadical
        (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
          Aconst.P (fun _ => Dd.U) Aconst.iU))
      (hVaryRadical : IsUnipotentRadical
        (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (m - 1 + 1))
          Avary.P (fun a : Fin (m - 1 + 1) => (image Dd a.val).J) Avary.iU))
      (hProdPositive : FiniteModelSteinbergR11.Domain K k
        (∏ᶜ fun _ : Fin (m - 1 + 1) => Dd.G)
        (HomogeneousQuotientProductNaturalityR8.groupMap k (Fin (m - 1 + 1))
          (fun _ => Dd.G) (fun _ => Dd.G)
          (HomogeneousQuotientSkewWordR8.predecessor (m - 1))
          (HomogeneousQuotientSkewWordR8.ambientStep
            k (m - 1) Dd.G (Iso.refl Dd.G) Dd.psi)))
      (V : Grp (Over (Spec (CommRingCat.of k))))
      (j : V ⟶ CyclicEndomorphismFixedR8.product D0.G (m - 1 + 1))
      (hj : IsClosedImmersion j.hom.hom.left)
      (qImage : CyclicEndomorphismFixedR8.product D0.U (m - 1 + 1) ⟶ V)
      (hImageSquare : qImage ≫ j =
        SkewEndomorphismNaturalityR8.productMap D0.i (m - 1 + 1) ≫
          SkewGroupSchemeFixedR8.skewEnd D0.G (1 : Aut D0.G) psiD (m - 1 + 1))
      (hImageInjective : Function.Injective qImage.hom.hom.left.appTop),
    let instTerminalUpperFinite : Finite (fixedPoints k F) := E0.finiteUpper
    let instTerminalLowerFinite : Finite (fixedPoints k E0.sigmaM) := E0.finiteLower
    let B0 := @EvenDOriginalProductModelsR58.constantProductModel
      k (inferInstance : Field k) K (inferInstance : Field K)
      (inferInstance : Fintype K) (inferInstance : Algebra K k)
      Dd (m - 1) E0.M iLevi psiL hrestrict F E0.sigmaM hpower hpowerL
      instTerminalUpperFinite instTerminalLowerFinite
      Aconst hQuotient hProdReductive hConstParabolic hProdLevi hConstComplete
      hConstRadical hProdPositive V j hj qImage hImageSquare hImageInjective
    let B1 := @EvenDOriginalProductModelsR58.varyingProductModel
      k (inferInstance : Field k) K (inferInstance : Field K)
      (inferInstance : Fintype K) (inferInstance : Algebra K k)
      Dd (m - 1) Ed.M iLevi psiL hrestrict F Ed.sigmaM hpower hpowerL
      Ed.finiteUpper Ed.finiteLower
      Avary hQuotient hProdReductive hVaryParabolic hProdLevi hVaryComplete
      hVaryRadical hProdPositive
    let eN0 : Nm ≃* fixedPoints k B0.sigma :=
      (TrialityOriginalGeometricCoordinatesR58.upperEquiv (hroot := hroot) d).trans
        (MulEquiv.subgroupCongr (congrArg (fixedPoints k)
          (HomogeneousQuotientSkewWordR8.groupMap_eq_skew
            k (m - 1) D0.G (1 : Aut D0.G) psiD).symm))
    let eL0 : Nm.subgroupOf Hm ≃* fixedPoints k B0.sigmaM :=
      (TrialityOriginalGeometricCoordinatesR58.lowerEquiv (hroot := hroot) d).trans
        (MulEquiv.subgroupCongr (congrArg (fixedPoints k)
          (HomogeneousQuotientSkewWordR8.groupMap_eq_skew
            k (m - 1) E0.M (1 : Aut E0.M) psiL).symm))
    let eN1 : Nm ≃* fixedPoints k B1.sigma := eN0
    let eL1 : Nm.subgroupOf Hm ≃* fixedPoints k B1.sigmaM := eL0
    let cU := EvenDOriginalLeviRadicalActionR57.leviRadical
      (F := K) (K := k) Dd F hQuotient Ed
    let hcU := EvenDOriginalLeviRadicalActionR57.leviRadical_normalizes
      (F := K) (K := k) Dd F hQuotient Ed
    let skew : TrialityOriginalSkewSourceR50.SkewData k Nm (Nm.subgroupOf Hm) :=
      set_option backward.isDefEq.respectTransparency true in
      let eN := TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper
      let eL := TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower
      EvenDTrialityVaryingSkewSourceR55.toSkewData
        (EvenDOriginalDLOperatorR57.varyingInput (F := K) (K := k)
          Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU eN eL)
    let Q1m := EvenDOriginalProductQuotientsR58.radicalQuotient Avary skew.QG
    let W1m := EvenDOriginalProductQuotientsR58.intersectionQuotient Avary
      (HomogeneousQuotientFiniteProductR8.inclusion k (Fin (skew.r + 1))
        (fun _ => skew.G) (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0)
        (HomogeneousQuotientSkewWordR8.targetInclusion k skew.r skew.G skew.H skew.J0 skew.i skew.j0))
      skew.P
    let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
    let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
    let s1raw := HomogeneousLangProductTranslationDataR8.sourceRestriction
      k (Fin (skew.r + 1)) skew.H skew.cH
    let t1component := HomogeneousSkewLangTranslationR8.targetRestriction
      k skew.r skew.H skew.J0 skew.cH skew.c0
    let t1raw := HomogeneousLangProductTranslationDataR8.targetRestriction
      k (Fin (skew.r + 1))
      (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0) t1component
    let cU1 := fun z : fixedPoints k B1.sigmaM => s1raw (eL1.symm z)
    let cJ1 := fun z : fixedPoints k B1.sigmaM => t1raw (eL1.symm z)
    ∀ (hUpper1trace : ∀ n : Nm, (eN1 n).val = a1raw n)
      (hLower1 : ∀ l : Nm.subgroupOf Hm,
        EvenDOriginalBDRNormalTraceR57.lowerPoint B1 (eL1 l) = b1raw l)
      (hcU1 : ∀ z : fixedPoints k B1.sigmaM,
        HomogeneousQuotientTranslationsR8.Normalizes k (i := B1.iU ≫ B1.iP)
          (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z) (cU1 z).hom)
      (hcJ1 : ∀ z : fixedPoints k B1.sigmaM,
        HomogeneousQuotientTranslationsR8.Normalizes k (i := B1.j)
          (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z) (cJ1 z).hom),
    let modelActionRaw1 := TrialityVaryingRawActionOnLocusR66.rawActionOnLocus
      K k Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU
      (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper)
      (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower)
      iLevi psiL hrestrict hpowerL Avary hProdReductive hVaryParabolic
      hProdLevi hVaryComplete hVaryRadical hProdPositive
    let rho1 := EvenDOriginalBDRNormalTraceR57.modelAction B1 Q1m skew.RG W1m cU1 cJ1 hcU1 hcJ1
    modelActionRaw1 = rho1.comp (eN1.prodCongr eL1).toMonoidHom := by
  actionCostR66 "00_PROOF_ENTRY"
  intro a0 E am bm hbm Nm Hm psiD Dd Ed psiL hpower hrestrict hpowerL
    Aconst Avary hProdReductive hConstParabolic hVaryParabolic hProdLevi
    hConstComplete hVaryComplete hConstRadical hVaryRadical hProdPositive
    V j hj qImage hImageSquare hImageInjective
    instTerminalUpperFinite instTerminalLowerFinite B0 B1 eN0 eL0 eN1 eL1
    cU hcU skew Q1m W1m a1raw b1raw s1raw t1component t1raw cU1 cJ1
    hUpper1trace hLower1 hcU1 hcJ1 modelActionRaw1 rho1
  actionCostR66 "01_CONTEXT_READY"
  have hPrefix := TrialityVaryingActionReindexR63.action_reindex
    K k Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU
    (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper)
    (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
      a0 H E d.data.upper d.data.upper_mem d.data.lower)
    iLevi psiL hrestrict hpowerL Avary hProdReductive hVaryParabolic
    hProdLevi hVaryComplete hVaryRadical hProdPositive
  actionCostR66 "02_PREFIX"
  have hUpperCoordinate := hPrefix eN1
  actionCostR66 "03_UPPER_COORDINATE"
  have hLowerCoordinate := hUpperCoordinate eL1
  actionCostR66 "04_LOWER_COORDINATE"
  have hUpperEquation := hLowerCoordinate hUpper1trace
  actionCostR66 "05_UPPER_EQUATION"
  have hInferred := hUpperEquation hLower1
  actionCostR66 "06_INFERRED_RESULT"
  have hConverted : modelActionRaw1 = rho1.comp (eN1.prodCongr eL1).toMonoidHom := hInferred
  actionCostR66 "07_CONVERTED_RESULT"
  exact hConverted

end Feit.TrialityActionApplicationDiagnosticR66
