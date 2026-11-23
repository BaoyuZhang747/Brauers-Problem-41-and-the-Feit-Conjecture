import Feit.TrialityOriginalPairStructureR46
import Feit.TrialityCoprimeFullOriginalR49

/-! Original T1 feeds the full-quotient T2 manuscript conclusion on the SAME
fixed group, algebraic Levi and chosen theta. The actual retained normalizer
producer derives the supplement; theta-normalizer membership derives lower
invariance. The lower character is the original theta pulled through an
explicit coordinate-pinned fixed-Levi identification. No supplement, theta
invariance, extension or common-return outcome is supplied. The exact original
Levi identification, finite properness and compact-support application remain
explicit; this is not a whole nonisolated proposition or new background proof. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalNormalizerCoprimeR49
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions

 theorem original_coprime_from_theta_normalizer
(k : Type) [Field k]
  (G : Grp (Over (Spec (CommRingCat.of k)))) (F : End G)
  [Fintype (fixedPoints k F)] (a0 : MulAut (fixedPoints k F))

{X : Type} [MulAction (Ambient a0) X]
  (D : LeviImages k G (X:=X)) (x : X)
  [Mono (D.inclusion x).hom.hom]
  (representative : Ambient a0 → End G)
  (himage : ∀ a y, (D.inclusion (a • y)).hom.hom.left.ker =
    (D.inclusion y ≫ representative a).hom.hom.left.ker)
  (FL : End (D.group x))
  [Finite (fixedPoints k FL)]
  (hFL : FL ≫ D.inclusion x=D.inclusion x ≫ F)
  (hcomm : ∀ a, representative a ≫ F=F ≫ representative a)
  (hupper : ∀ a n, (originalUpper k G F a0 a n).val=pointEnd k (representative a) n.val)


{TD : Type} [Group TD] (FD : TD →* TD)
  (series : TD → Set (Irr (fixedPoints k FL)))
  (dualOperator : MulAction.stabilizer (Ambient a0) x → TD → TD)
  (hcov : ∀ a t chi, chi∈series t ↔
    Irr.automorphism (E6O7OriginalLowerActionR45.lowerAction
      k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper a)
      chi∈series (dualOperator a t))
  (hrational : ∀ z, FD z=z → ∀ t, series (z*t*z⁻¹)=series t)


(t : TD)


    (y0 : fixedPoints k F) (sigma : End G) (tauL : End (D.group x))
    (hrep : representative (⟨y0,generatorAut a0⟩ : Ambient a0)=
      innerEnd k G y0.val*sigma)
    (hsquare : tauL ≫ D.inclusion x=D.inclusion x ≫ (innerEnd k G y0.val*sigma))
    (hTauDominant : IsDominant tauL.hom.hom.left)
    (hLeviReduced : IsReduced (D.group x).X.left)
    (z : TD) (hz : FD z=z)
    (hdual : ∀ ha : (⟨y0,generatorAut a0⟩ : Ambient a0)∈MulAction.stabilizer (Ambient a0) x,
      dualOperator ⟨⟨y0,generatorAut a0⟩,ha⟩ t=z*t*z⁻¹)
    (hinner : ∀ b : fixedPoints k FL,
      representative (SemidirectProduct.inl ((fixedMap k (D.inclusion x) FL F hFL) b))=
        innerEnd k G (pointMap k (D.inclusion x) b.val))
    {W Q Qstar : Type} [Group W] [Group Q] [Group Qstar]
    (q : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper) (series t)) ⊤ →* Q)
    (hq : q.ker=((fixedMap k (D.inclusion x) FL F hFL)).range.comap
      (E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper) (series t)) ⊤).subtype)
    (iDual : W →* TD) (Lstar : Subgroup W)
    (qstar : W →* Qstar) (hqstar : qstar.ker=Lstar)
    (quotientDual : Q →* Qstar) (hfaithful : Function.Injective quotientDual)
    (hcentral : (Subgroup.centralizer ({t} : Set TD)).comap iDual≤Lstar)
    (htransport : ∀ n : E6O8DualNormalizerR44.normalPair (Subgroup.zpowers a0).subtype (pairStabilizer x (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper) (series t)) ⊤,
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
    (hR : ∀ (a : MulAction.stabilizer (Ambient a0) x) beta,
      beta∈series t → ∀ n,
      R (Irr.automorphism ((E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper) a) beta).closureValue n=
        R beta.closureValue ((originalUpper k G F a0 a.val).symm n))
    (phi : MulAut (fixedPoints k F)) (period : ℕ)
    (recognition : G2OriginalIsolatedOddR29.FieldRecognition phi period)
    (hselected : a0=phi^selectedPower phi chi)
    (H : Subgroup (Ambient a0)) (hH : H=(((SelectorStabilizerGeometryR2.automorphisms theta).comap (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper)).map (MulAction.stabilizer (Ambient a0) x).subtype))
    (eLower : (normal a0).subgroupOf H ≃* fixedPoints k FL)
    (eLower_val : ∀ n : (normal a0).subgroupOf H,
      (fixedMap k (D.inclusion x) FL F hFL) (eLower n)=(n.val.val : Ambient a0).left)
    (eLower_action : ∀ (a : MulAction.stabilizer (Ambient a0) x) (h : H),
      h.val=a.val → ∀ n : (normal a0).subgroupOf H,
      eLower (conjugationAction ((normal a0).subgroupOf H) h n)=
        (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper) a (eLower n))
    [IsAlgClosed k] {p : ℕ} [CharP k p]
    (u : actualUpper (normal a0) (⊤ : Subgroup (Ambient a0 ⧸ normal a0)))
    (huH : (u : Ambient a0)∈H) (m : ℕ) (hperiod : u^m=1)
    (horder : orderOf (preimageMap (normal a0) (⊤ : Subgroup (Ambient a0 ⧸ normal a0)) u)=m)
    (hgen : Subgroup.zpowers (preimageMap (normal a0) (⊤ : Subgroup (Ambient a0 ⧸ normal a0)) u)=⊤)
    (Dm : TrialityFiniteLeviOriginalLocalR48.Source
      (N := normal a0) (H := H) (E := (⊤ : Subgroup (Ambient a0 ⧸ normal a0)))
      (u := u) (huH := huH) (k := k) (p := p)
      (chi := originalCharacter a0 chi) (theta := pullbackIrr eLower theta))
    (hproper : normal a0 ⊓ H<normal a0) :
    ∃ Q : CyclotomicMatchedPairRealization (fixedPoints k F) chi.realization (characterStabilizer chi),
      Q.pair.alpha.field=theta.field := by
  have hchi : Irr.automorphism a0 chi=chi := by
    rw [hselected]
    exact (CyclicCharacterStabilizerR12.selected_data phi chi).2.2.2
  have hstructure := TrialityOriginalPairStructureR46.original_theta_pair_structure
    k G F a0 D x representative himage FL hFL hcomm hupper FD series dualOperator
    hcov hrational t y0 sigma tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
    hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
    hpartition R chi theta sign hchi htheta heq hunique hR
  have hcover : normal a0 ⊔ H=⊤ := by
    rw [hH]
    exact hstructure.1
  have hinvTheta : ∀ (h : H) (n : (normal a0).subgroupOf H),
      pullbackIrr eLower theta (conjugationAction ((normal a0).subgroupOf H) h n)=
        pullbackIrr eLower theta n := by
    intro h n
    have hh : h.val∈(((SelectorStabilizerGeometryR2.automorphisms theta).comap (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper)).map (MulAction.stabilizer (Ambient a0) x).subtype) := by rw [← hH];exact h.property
    obtain ⟨a,ha,haeq⟩ := hh
    simp only [VirtualFiberProduct.pullbackIrr_apply]
    have hfixed : theta ((E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper) a (eLower n))=theta (eLower n) :=
      (Irr.automorphism_eq_self_iff ((E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper) a) theta).mp ha (eLower n)
    exact (congrArg theta (eLower_action a h haeq.symm n)).trans hfixed
  obtain ⟨Q,hfield⟩ := TrialityCoprimeFullOriginalR49.original_coprime_full_stabilizer
    phi period recognition chi a0 hselected H hcover (pullbackIrr eLower theta)
    u huH m hperiod horder hgen Dm hinvTheta hproper
  exact ⟨Q,hfield.trans (VirtualCentralizer.pullbackIrr_field eLower theta)⟩

#check original_coprime_from_theta_normalizer
end Feit.TrialityOriginalNormalizerCoprimeR49
