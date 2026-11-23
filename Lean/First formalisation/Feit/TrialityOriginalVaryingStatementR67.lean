import Feit.TrialityVaryingActionReindexR63
import Feit.TrialityOriginalRawActionComparisonR66
import Feit.TrialityVaryingRawTraceR63
import Feit.TrialityVaryingSourceTargetCertificatesR67

/-! Cached exact original varying proposition, not a proof of its trace equality.
The original parameters and every constructed tail context are retained.
This support module must be independently accepted before any host reuse. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalVaryingStatementR67

-- Premise retrieval only: all declarations still undergo ordinary kernel checking.
run_cmd Lean.modifyEnv fun env =>
  Lean.LibrarySuggestions.nameDenyListExt.addEntry env "TrialityOriginalVaryingStatementR67"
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

/-- Exact generic predicate transport used in the original proposition. -/
private theorem predicateOfPointReindex
    {L L' : Type} {X : Type*} [Group L] [Group L'] (e : L ≃* L')
    (point : L' → X) (rawPoint : L → X) (P : X → L → Prop)
    (hPoint : ∀ l, point (e l) = rawPoint l)
    (hP : ∀ l, P (rawPoint l) l) :
    ∀ z, P (point z) (e.symm z) := fun z =>
  Eq.mpr (congrArg (fun p : X => P p (e.symm z))
    ((congrArg point (e.apply_symm_apply z)).symm.trans (hPoint (e.symm z))))
    (hP (e.symm z))

section
set_option stderrAsMessages false

run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_VARYING_STATEMENT_BEFORE_PUBLIC_COMMAND"
    (← IO.getStderr).flush

set_option cleanup.letToHave false in
/-- Reflexivity stores the exact proposition in TYPE; it does not prove that proposition. -/
theorem statement_representation_reflexive
    (K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
    (D0 : Data k) (F : End D0.G)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
    (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)
    (E0 : ParabolicData (F := K) D0 F hQuotient)
    (sigma : End D0.G) (tauL : End E0.M) (iLevi : E0.M ⟶ D0.G)
    (hFL : E0.sigmaM ≫ iLevi = iLevi ≫ F)
    (y0 : fixedPoints k F) (m : ℕ) (hroot : sigma ^ m = F)
    (hDomainG : FiniteModelSteinbergR11.Domain K k D0.G sigma)
    [Fintype (fixedPoints k F)] [Finite (fixedPoints k E0.sigmaM)] :
    let originalStatement : Prop :=
      let a0 := fixedAut k D0.G K sigma F
        (commute_of_power k D0.G sigma F m hroot) hDomainG
      ∀ (H : Subgroup (Ambient a0))
        (theta : Irr (fixedPoints k E0.sigmaM))
        (d : OriginalGeometricData k D0.G E0.M iLevi sigma F E0.sigmaM tauL hFL y0
          a0
          H theta m)
        {p : ℕ} [CharP k p] (hp : p.Prime)
        (C : ClassicalCompactSupportInterfaceR8.PublishedCompactSupport k p)
        (hSupport : ClassicalCompactSupportInterfaceR8.SupportInput C)
        (hIso : ClassicalCompactSupportInterfaceR8.IsomorphismTransportInput C)
        (ell : ClassicalCompactSupportInterfaceR8.CoefficientPrime p),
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
      let eNOriginal := TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper
      let eLOriginal := TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower
      let I := EvenDOriginalDLOperatorR57.varyingInput (F := K) (K := k)
        Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU
        eNOriginal eLOriginal
      let skew := EvenDTrialityVaryingSkewSourceR55.toSkewData I
      let B1 := @EvenDOriginalProductModelsR58.varyingProductModel
        k (inferInstance : Field k) K (inferInstance : Field K)
        (inferInstance : Fintype K) (inferInstance : Algebra K k)
        Dd (m - 1) Ed.M iLevi psiL hrestrict F Ed.sigmaM hpower hpowerL
        Ed.finiteUpper Ed.finiteLower
        Avary hQuotient hProdReductive hVaryParabolic hProdLevi hVaryComplete
        hVaryRadical hProdPositive
      let eN1 := TrialityOriginalRawCoordinatesR66.rawUpperEquiv (hroot := hroot) d
      let eL1 := TrialityOriginalRawCoordinatesR66.rawLowerEquiv (hroot := hroot) d
      let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
      let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
      ∀ (hUpper1trace : ∀ n, (eN1 n).val = a1raw n)
        (hLower1 : ∀ l, EvenDOriginalBDRNormalTraceR57.lowerPoint B1 (eL1 l) = b1raw l),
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
      let s1raw := HomogeneousLangProductTranslationDataR8.sourceRestriction
        k (Fin (skew.r + 1)) skew.H skew.cH
      let t1component := HomogeneousSkewLangTranslationR8.targetRestriction
        k skew.r skew.H skew.J0 skew.cH skew.c0
      let t1raw := HomogeneousLangProductTranslationDataR8.targetRestriction
        k (Fin (skew.r + 1))
        (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0) t1component
      let cUModel := fun z : fixedPoints k B1.sigmaM => s1raw (eL1.symm z)
      let cJModel := fun z : fixedPoints k B1.sigmaM => t1raw (eL1.symm z)
      let certPair := TrialityVaryingSourceTargetCertificatesR67.certificates K k Dd (m - 1) F hpower
        hQuotient hProduct Ed cU hcU
        eNOriginal eLOriginal
        iLevi psiL hrestrict hpowerL Avary hProdReductive hVaryParabolic
        hProdLevi hVaryComplete hVaryRadical hProdPositive
      let cert := certPair.1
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
        predicateOfPointReindex eL1
          (EvenDOriginalBDRNormalTraceR57.lowerPoint B1) b1raw
          (fun point l => HomogeneousQuotientTranslationsR8.Normalizes k
            (i := B1.iU ≫ B1.iP) point (s1raw l).hom)
          hLower1 cert.2.2.2
      let hcJModel : ∀ z, HomogeneousQuotientTranslationsR8.Normalizes k
        (i := B1.j) (EvenDOriginalBDRNormalTraceR57.lowerPoint B1 z)
        (cJModel z).hom :=
        predicateOfPointReindex eL1
          (EvenDOriginalBDRNormalTraceR57.lowerPoint B1) b1raw
          (fun point l => HomogeneousQuotientTranslationsR8.Normalizes k
            (i := B1.j) point (t1raw l).hom)
          hLower1 certPair.2
      let rho1 := EvenDOriginalBDRNormalTraceR57.modelAction B1 Q1m skew.RG W1m
        cUModel cJModel hcUModel hcJModel
      ∀ n l,
        ClassicalCompactSupportInterfaceR8.eulerTrace C
          (TrialityOriginalSkewSourceR50.comparisonData skew).source ell
          (TrialityOriginalSkewSourceR50.comparisonData skew).sourceAction (n,l) =
        ClassicalCompactSupportInterfaceR8.eulerTrace C Y1 ell rho1 (eN1 n,eL1 l)
    originalStatement = originalStatement := by
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_VARYING_STATEMENT_ENTRY"
      (← IO.getStderr).flush
  intro originalStatement
  run_tac do
    liftM (m := IO) do
      IO.eprintln "FEIT_VARYING_STATEMENT_AFTER_INTRO"
      (← IO.getStderr).flush
  exact Eq.refl originalStatement


run_cmd do
  liftM (m := IO) do
    IO.eprintln "FEIT_VARYING_STATEMENT_AFTER_PUBLIC_COMMAND"
    (← IO.getStderr).flush

end

end Feit.TrialityOriginalVaryingStatementR67
