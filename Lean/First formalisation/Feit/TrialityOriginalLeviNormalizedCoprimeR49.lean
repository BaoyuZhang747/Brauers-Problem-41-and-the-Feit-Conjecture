import Feit.TrialityOriginalNormalizedCoprimeR49
import Feit.TrialityOriginalLowerEquivalenceR49

/-! The original group/series data constructs BOTH the exact lower
coordinate equivalence and the corrected word internally. The finite-Levi
source remains indexed by those SAME choices, with the original theta.
The retained final theorem returns the full original-S stabilizer matched
realization and theta.field. No independent lower-equivalence, normalized
word, supplement, invariance or local-return outcome is assumed. Actual
finite-model/series/cohomology and finite-properness applicability remains. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalLeviNormalizedCoprimeR49
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions

open TrialityOriginalNormalizedCoprimeR49

theorem original_coprime_from_original_data
(K k : Type) [Field K] [Fintype K] [Field k] [Algebra K k] [IsAlgClosed k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (sigma F : End G)
  (m : ℕ) (hroot : sigma^m=F)
  (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)
  [Fintype (fixedPoints k F)]

{X : Type} [MulAction (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  [Finite (fixedPoints k FL)]
  (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
  (hDomainL : FiniteModelSteinbergR11.Domain K k (D.group x) FL)
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a n).val=pointEnd k (representative a) n.val)


{TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x → TD → TD)
  (hcov : ∀ a t chi, chi∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper a)
      chi∈series (dualOperator a t))
  (hrational : ∀ z, FD z=z → ∀ t, series (z*t*z⁻¹)=series t)


(t : TD)


    (y0 : fixedPoints k F) (tauL : End (D.group x))
    (hrep : representative (⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))=
      innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hTauDominant : IsDominant tauL.hom.hom.left)
    (hLeviReduced : IsReduced (D.group x).X.left)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))∈MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x,
      dualOperator ⟨⟨y0,generatorAut (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩,ha⟩ t=z*t*z⁻¹)
    (hinner : ∀ b : fixedPoints k FL,
      representative (SemidirectProduct.inl ((fixedMap k (D.inclusion x) FL F hFL) b))=
        innerEnd k G (pointMap k (D.inclusion x) b.val))
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤ →* Q)
    (hq : q.ker=((fixedMap k (D.inclusion x) FL F hFL)).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) (series t)) ⊤,
      ∃ d : W, quotientDual (q n)=qstar d ∧ ∃ l : Lstar,
        iDual d*t*(iDual d)⁻¹=iDual l.val*t*(iDual l.val)⁻¹)
    (hpartition : ∀ t u beta, beta∈series t → beta∈series u → series t=series u)
    (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (fixedPoints k F → cyclotomicClosure))
    (chi : Irr (fixedPoints k F)) (theta : Irr (fixedPoints k FL)) (sign : ℕ)
    (htheta : theta∈series t)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R theta.closureValue n : ℂ))
    (hunique : ∀ beta : Irr (fixedPoints k FL), beta∈series t →
      (∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ)) → beta=theta)
    (hR : ∀ (a : MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x) beta,
      beta∈series t → ∀ n,
      R (Irr.automorphism ((E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper) a) beta).closureValue n=
        R beta.closureValue ((originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a.val).symm n))
    (phi : MulAut (fixedPoints k F)) (period : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi period)
    (hselected : (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=phi^selectedPower phi chi)
    (H : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))) (hH : H=(((SelectorStabilizerGeometryR2.automorphisms theta).comap (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper)).map (MulAction.stabilizer (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x).subtype))
    (haorder : orderOf (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=m)
    {p : ℕ} [CharP k p]
    (Dm : TrialityFiniteLeviOriginalLocalR48.Source
      (N := normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) (H := H) (E := (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))))
      (u := (corrected_upper K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi theta sign htheta heq hunique hR phi period recognition hselected H hH haorder).val) (huH := (corrected_upper K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi theta sign htheta heq hunique hR phi period recognition hselected H hH haorder).property.1) (k := k) (p := p)
      (chi := originalCharacter (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) chi) (theta := pullbackIrr (TrialityOriginalLowerEquivalenceR49.original_lower_coordinates
      k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) D x representative himage FL hFL hcomm hupper FD series dualOperator
      hcov hrational t y0 sigma tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi theta sign htheta heq hunique hR phi period recognition hselected H hH).val theta))
    (hproper : normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⊓ H<normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) :
    ∃ Q : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  let lower := TrialityOriginalLowerEquivalenceR49.original_lower_coordinates
      k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) D x representative himage FL hFL hcomm hupper FD series dualOperator
      hcov hrational t y0 sigma tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi theta sign htheta heq hunique hR phi period recognition hselected H hH
  exact TrialityOriginalNormalizedCoprimeR49.original_normalized_coprime
    K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
    FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
    hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
    hpartition R chi theta sign htheta heq hunique hR phi period recognition hselected
    H hH haorder lower.val lower.property Dm hproper

set_option pp.maxSteps 20000 in
#check original_coprime_from_original_data
end Feit.TrialityOriginalLeviNormalizedCoprimeR49
