import Feit.TrialityOriginalThetaNormalizationR46
import Feit.TrialityOriginalNormalizerCoordinatesR49

/-! The exact retained original normalization chooses the corrected word.
The finite-Levi source is indexed by THAT chosen word and its actual
chosen-theta normalizer membership; there is no independent root and no
universally stronger source premise. Period/order/generation follow the
retained normalization and actual cyclic quotient. The final construction
reuses the original-coordinate T1/T2 caller with unchanged full actors and
the same original theta field. Precise finite-model/Lang, coordinate,
finite-Levi and finite-properness source applications remain explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalNormalizedCoprimeR49
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12 FiniteModelFixedActionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions

def corrected_upper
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
 :
    {u : actualUpper (normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))) //
      (u : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))∈H ∧ u^m=1 ∧
      (preimageMap (normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))) u).val=generator (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)} := by
  classical
  apply Classical.choice
  have hchi : Irr.automorphism (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) chi=chi := by
    rw [hselected]
    exact (CyclicCharacterStabilizerR12.selected_data phi chi).2.2.2
  have hnorm :=
    TrialityOriginalThetaNormalizationR46.exists_original_theta_normalization
      K k G sigma F m hroot hDomainG D x representative himage FL hFL hcomm hupper
      FD series dualOperator hcov hrational t hLang hDomainL tauL y0 hrep hsquare
      hTauDominant hLeviReduced z hz hdual hinner q hq iDual Lstar qstar hqstar
      quotientDual hfaithful hcentral htransport haorder
      hpartition R chi theta sign hchi htheta heq hunique hR
  rcases hnorm with ⟨b,h,w,hw,hU,hpow,hord,hproj,hrest⟩
  let u : actualUpper (normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))) := ⟨w,by trivial⟩
  refine ⟨⟨u,?_,?_,?_⟩⟩
  · change w∈H
    exact hH.symm ▸ hU
  · exact Subtype.ext hpow
  · exact hproj

theorem original_normalized_coprime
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
    (eLower : (normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subgroupOf H ≃* fixedPoints k FL)
    (eLower_val : ∀ n : (normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subgroupOf H,
      (fixedMap k (D.inclusion x) FL F hFL) (eLower n)=(n.val.val : Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).left)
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
      (chi := originalCharacter (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) chi) (theta := pullbackIrr eLower theta))
    (hproper : normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⊓ H<normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) :
    ∃ Q : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  let W := (corrected_upper K k G sigma F m hroot hDomainG D x representative himage FL hLang hDomainL hFL hcomm hupper
      FD series dualOperator hcov hrational t y0 tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
      hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
      hpartition R chi theta sign htheta heq hunique hR phi period recognition hselected H hH haorder)
  let u := W.val
  have hproj : (preimageMap (normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))) u).val=generator (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) := W.property.2.2
  have horder : orderOf (preimageMap (normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))) u)=m := by
    calc
      _=orderOf ((preimageMap (normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))) u).val) :=
        (orderOf_injective (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))).subtype
          Subtype.val_injective _).symm
      _=orderOf (generator (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) := congrArg orderOf hproj
      _=m := (generator_order (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).trans haorder
  have hgen : Subgroup.zpowers (preimageMap (normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))) u)=⊤ := by
    apply top_unique
    intro q _
    have hspan : q.val∈Subgroup.zpowers (generator (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) :=
      generator_spans (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) q.val
    have hzspan : ∃ z : ℤ, (generator (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))^z=q.val :=
      Subgroup.mem_zpowers_iff.mp hspan
    rcases hzspan with ⟨z,hz⟩
    apply Subgroup.mem_zpowers_iff.mpr
    refine ⟨z,Subtype.ext ?_⟩
    change (preimageMap (normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) (⊤ : Subgroup (Ambient (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ⧸ normal (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))) u).val^z=q.val
    rw [hproj]
    exact hz
  exact TrialityOriginalNormalizerCoordinatesR49.original_coprime_from_theta_coordinates
    k G F (FiniteModelFixedActionR12.fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) D x representative himage FL hFL hcomm hupper FD series dualOperator
    hcov hrational t y0 sigma tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
    hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
    hpartition R chi theta sign htheta heq hunique hR phi period recognition hselected
    H hH eLower eLower_val u W.property.1 m W.property.2.1 horder hgen Dm hproper

set_option pp.maxSteps 20000 in
#check corrected_upper
set_option pp.maxSteps 20000 in
#check original_normalized_coprime
end Feit.TrialityOriginalNormalizedCoprimeR49
