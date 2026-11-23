import Feit.TrialityCoprimeOriginalPairNormalizationR46
import Feit.TrialityCoprimeOriginalPairCharacterR45

/-! Original triality T2 normalization in the SAME chosen-theta normalizer U.
The geometric pair normalization and the signed unique-preimage character
identification are applied together. All correction, period, order and Lang
witnesses are the ones returned by the retained normalization. No new norm
argument or desired U-membership is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalThetaNormalizationR46
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open FiniteModelFixedActionR12 CyclicAutomorphismAmbient LangNormCarrier
open E6O7AlgebraicSeriesPairR45 TrialityCoprimeOriginalPairSeedR45

variable (K k : Type) [Field K] [Fintype K] [Field k]
  [Algebra K k] [IsAlgClosed k]
  (G : Grp (Over (Spec (CommRingCat.of k))))
  (sigma F : End G) (m : ℕ) (hroot : sigma^m=F)
  (hDomainG : FiniteModelSteinbergR11.Domain K k G sigma)

variable {X : Type} [MulAction (Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  [Finite (fixedPoints k FL)]
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a n).val=
    pointEnd k (representative a) n.val)

local notation "f" => fixedMap k (D.inclusion x) FL F hFL
local notation "lower" => E6O7OriginalLowerActionR45.lowerAction
  k G D x representative himage F FL hFL hcomm (originalUpper k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper

variable {TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x → TD → TD)
  (hcov : ∀ a t chi, chi∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) hupper a)
      chi∈series (dualOperator a t))
  (hrational : ∀ z, FD z=z → ∀ t, series (z*t*z⁻¹)=series t)
  (t : TD)
local notation "P" => pairStabilizer x lower (series t)

include himage hcov hrational hupper in
/-- The corrected word lies in the literal chosen-theta normalizer U. -/
theorem exists_original_theta_normalization
    (hLang : FiniteModelSteinbergGeneralR11.LangStatement)
    (hDomainL : FiniteModelSteinbergR11.Domain K k (D.group x) FL)
    (tauL : End (D.group x)) (y0 : fixedPoints k F)
    (hrep : representative (⟨y0,generatorAut (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))=
      innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hTauDominant : IsDominant tauL.hom.hom.left)
    (hLeviReduced : IsReduced (D.group x).X.left)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG))∈MulAction.stabilizer (Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x,
      dualOperator ⟨⟨y0,generatorAut (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩,ha⟩ t=z*t*z⁻¹)
    (hinner : ∀ b : fixedPoints k FL,
      representative (SemidirectProduct.inl (f b))=
        innerEnd k G (pointMap k (D.inclusion x) b.val))
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype P ⊤ →* Q)
    (hq : q.ker=(f).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype P ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)).subtype P ⊤,
      ∃ d : W, quotientDual (q n)=qstar d ∧ ∃ l : Lstar,
        iDual d*t*(iDual d)⁻¹=iDual l.val*t*(iDual l.val)⁻¹)
    (haorder : orderOf (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)=m)
    (hpartition : ∀ t u beta, beta∈series t → beta∈series u → series t=series u)
    (R : (fixedPoints k FL → cyclotomicClosure) →ₗ[cyclotomicClosure]
      (fixedPoints k F → cyclotomicClosure))
    (chi : Irr (fixedPoints k F)) (theta : Irr (fixedPoints k FL)) (sign : ℕ)
    (hchi : Irr.automorphism (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) chi=chi) (htheta : theta∈series t)
    (heq : ∀ n, chi n=((-1 : cyclotomicClosure)^sign*R theta.closureValue n : ℂ))
    (hunique : ∀ beta : Irr (fixedPoints k FL), beta∈series t →
      (∀ n, chi n=((-1 : cyclotomicClosure)^sign*R beta.closureValue n : ℂ)) → beta=theta)
    (hR : ∀ (a : MulAction.stabilizer (Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x) beta,
      beta∈series t → ∀ n,
      R (Irr.automorphism (lower a) beta).closureValue n=
        R beta.closureValue ((originalUpper k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) a.val).symm n)) :
    ∃ (b : fixedPoints k FL) (h : fixedPoints k F) (w : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)),
      w=(⟨f b*y0,generatorAut (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)⟩ : Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) ∧
      w∈(((SelectorStabilizerGeometryR2.automorphisms theta).comap lower).map
        (MulAction.stabilizer (Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x).subtype) ∧ w^m=1 ∧ orderOf w=m ∧
      QuotientGroup.mk' (normal (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) w=generator (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) ∧
      (innerEnd k (D.group x) b.val*tauL)^m=FL ∧
      (innerEnd k G (pointMap k (D.inclusion x) b.val*y0.val)*sigma)^m=F ∧
      twistedProduct (pointEnd k sigma) (pointMap k (D.inclusion x) b.val*y0.val) m=1 ∧
      h.val⁻¹*pointEnd k sigma h.val=pointMap k (D.inclusion x) b.val*y0.val ∧
      (GroupSchemeImageNormalizerR8.innerHom k G h.val).symm.conj sigma=
        innerEnd k G (pointMap k (D.inclusion x) b.val*y0.val)*sigma := by
  have hpair : P=((SelectorStabilizerGeometryR2.automorphisms theta).comap lower).map
      (MulAction.stabilizer (Ambient (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG)) x).subtype :=
    TrialityCoprimeOriginalPairCharacterR45.original_theta_pair_equality
      k G F (fixedAut k G K sigma F (commute_of_power k G sigma F m hroot) hDomainG) D x representative himage FL hFL hcomm hupper
      series dualOperator hcov hpartition R chi theta t sign hchi htheta heq hunique hR
  obtain ⟨b,h,w,hw,hP,hrest⟩ :=
    TrialityCoprimeOriginalPairNormalizationR46.exists_original_pair_normalization
      K k G sigma F m hroot hDomainG D x representative himage FL hFL hcomm hupper
      FD series dualOperator hcov hrational t hLang hDomainL tauL y0 hrep hsquare
      hTauDominant hLeviReduced z hz hdual hinner q hq iDual Lstar qstar hqstar
      quotientDual hfaithful hcentral htransport haorder
  exact ⟨b,h,w,hw,hpair ▸ hP,hrest⟩

end Feit.TrialityOriginalThetaNormalizationR46
