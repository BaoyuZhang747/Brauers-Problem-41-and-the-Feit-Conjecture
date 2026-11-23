import Feit.TrialityVaryingActionReindexR63
import Feit.TrialityOriginalRawCoordinatesR66
import Feit.TrialityOriginalTerminalFModelR58
import Feit.EvenDOriginalLeviRadicalActionR57

/-! One original-coordinate specialization of the accepted action comparison.
The two coordinate values come from the SAME OriginalGeometricData. Only the
varying construction and its two existing forward point equations are retained.
The inferred result is the actual ordinary equality supplied by action_reindex;
the original caller's presentation conversion remains a separate obligation. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalRawActionComparisonR66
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

set_option maxHeartbeats 400000 in
/-- The accepted action equality at the two actual original raw coordinates. -/
def action_comparison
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
      H theta m) :=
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
    let eN1 := TrialityOriginalRawCoordinatesR66.rawUpperEquiv (hroot := hroot) d
    let eL1 := TrialityOriginalRawCoordinatesR66.rawLowerEquiv (hroot := hroot) d
    let a1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.a
    let b1raw := (HomogeneousSkewLangTranslationR8.pointTuple k skew.r skew.G skew.psi).comp skew.b
    fun (hUpper1trace : ∀ n, (eN1 n).val = a1raw n)
      (hLower1 : ∀ l, EvenDOriginalBDRNormalTraceR57.lowerPoint B1 (eL1 l) = b1raw l) =>
    TrialityVaryingActionReindexR63.action_reindex
      K k Dd (m - 1) F hpower hQuotient hProduct Ed cU hcU
      (TrialityOriginalCoprimeOrdinaryR58.originalUpperEquiv a0 E d.data.upper)
      (TrialityOriginalCoprimeOrdinaryR58.originalLowerEquiv
        a0 H E d.data.upper d.data.upper_mem d.data.lower)
      iLevi psiL hrestrict hpowerL Avary hProdReductive hVaryParabolic
      hProdLevi hVaryComplete hVaryRadical hProdPositive
      eN1 eL1 hUpper1trace hLower1

end Feit.TrialityOriginalRawActionComparisonR66
