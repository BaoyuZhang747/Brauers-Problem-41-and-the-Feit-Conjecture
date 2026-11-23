import Feit.TrialityVaryingTargetNormalizationR67

/-! Paired source and target certificates at the SAME constructed varying model.
Both components are applications of already accepted providers. Pairing once in
the abstract original context supports one later host specialization; it adds no
normalization premise and replays no provider proof. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityVaryingSourceTargetCertificatesR67
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open AlgebraicHomogeneousQuotientStatementR8 GeneralReductiveDLSourceR57
open EvenDTrialityVaryingImagesR55 EvenDOriginalDLVarietyR57

local instance overFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Over (Spec (CommRingCat.of k))) :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks
local instance groupFiniteLimits (k : Type) [Field k] :
    HasFiniteLimits (Grp (Over (Spec (CommRingCat.of k)))) where
  out _ := inferInstance

theorem certificates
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
    let iRaw1trace := HomogeneousQuotientFiniteProductR8.inclusion k
      (Fin (skew.r + 1)) (fun _ => skew.G) skew.H skew.i
    let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
    let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
    let s1raw := HomogeneousLangProductTranslationDataR8.sourceRestriction
      k (Fin (skew.r + 1)) skew.H skew.cH
    let t1component := HomogeneousSkewLangTranslationR8.targetRestriction
      k skew.r skew.H skew.J0 skew.cH skew.c0
    let t1raw := HomogeneousLangProductTranslationDataR8.targetRestriction
      k (Fin (skew.r + 1))
      (HomogeneousQuotientSkewWordR8.targetGroup k skew.r skew.H skew.J0) t1component
    ((iRaw1trace ≫ B1.sigma = B1.step ≫ B1.j) ∧
      (∀ n : N, a1raw n ≫ B1.sigma.hom.hom = a1raw n) ∧
      (∀ l : L, b1raw l ≫ B1.sigma.hom.hom = b1raw l) ∧
      (∀ l : L, HomogeneousQuotientTranslationsR8.Normalizes k
        (i := B1.iU ≫ B1.iP) (b1raw l) (s1raw l).hom)) ∧
    (∀ l : L, HomogeneousQuotientTranslationsR8.Normalizes k
      (i := B1.j) (b1raw l) (t1raw l).hom) := by
  classical
  intro I skew B1 iRaw1trace a1raw b1raw s1raw t1component t1raw
  constructor
  · exact TrialityVaryingCertificatesR63.certificates K k D r F hpower hQuotient hProduct E cU hcU eN eL
      ell psiM hrestrict hpowerM A hReductive hParabolic hLevi hComplete
      hUnipotentRadical hPositive
  · exact TrialityVaryingTargetNormalizationR67.target_normalizes K k D r F hpower hQuotient hProduct E cU hcU eN eL
      ell psiM hrestrict hpowerM A hReductive hParabolic hLevi hComplete
      hUnipotentRadical hPositive

end Feit.TrialityVaryingSourceTargetCertificatesR67
