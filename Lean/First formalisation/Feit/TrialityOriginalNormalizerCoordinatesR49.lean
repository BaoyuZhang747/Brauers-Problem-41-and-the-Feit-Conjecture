import Feit.TrialityOriginalNormalizerCoprimeR49

/-! The SAME original coordinate-pinned Levi identification automatically
intertwines the actual conjugation and the retained algebraic lower action.
This removes the eLower_action premise from the original T1-to-T2 caller;
the existing supplement, lower invariance and matched-realization proofs
are reused unchanged. Original eLower/finite-Levi/normalization/properness
applications remain explicit. No new geometric or representation theory. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalNormalizerCoordinatesR49
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions

 theorem original_coprime_from_theta_coordinates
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
  have eLower_action : ∀ (a : MulAction.stabilizer (Ambient a0) x) (h : H),
      h.val=a.val → ∀ n : (normal a0).subgroupOf H,
      eLower (conjugationAction ((normal a0).subgroupOf H) h n)=
        (E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm (originalUpper k G F a0) hupper) a (eLower n) := by
    intro a h haeq n
    apply fixedMap_injective k (D.inclusion x) FL F hFL
    have hright : (fixedMap k (D.inclusion x) FL F hFL)
        ((E6O7OriginalLowerActionR45.lowerAction k G D x representative himage F FL hFL hcomm
          (originalUpper k G F a0) hupper) a (eLower n)) =
        originalUpper k G F a0 a.val (n.val.val : Ambient a0).left :=
      (E6O7OriginalLowerActionR45.lower_equivariant
        k G D x representative himage F FL hFL hcomm
        (originalUpper k G F a0) hupper a (eLower n)).trans
        (congrArg (originalUpper k G F a0 a.val) (eLower_val n))
    have hn : (SemidirectProduct.inl (n.val.val : Ambient a0).left : Ambient a0)=n.val.val := by
      apply SemidirectProduct.ext
      · rfl
      · exact n.property.symm
    have hc := RegularSemilinearExtensionR8.special_conjugation
      (MonoidHom.id (fixedPoints k F)) MulAut.conj
      (Subgroup.zpowers a0).subtype (Subgroup.zpowers a0).subtype
      Function.injective_id (fun _ _ => rfl) (fun _ _ => rfl)
      h.val (n.val.val : Ambient a0).left
    change (SemidirectProduct.inl (originalUpper k G F a0 h.val
      (n.val.val : Ambient a0).left) : Ambient a0)=
      h.val*SemidirectProduct.inl (n.val.val : Ambient a0).left*h.val⁻¹ at hc
    have hleft := congrArg (fun z : Ambient a0 => z.left)
      (hc.trans (congrArg (fun z : Ambient a0 => h.val*z*h.val⁻¹) hn))
    have hcoord : (h.val*n.val.val*h.val⁻¹ : Ambient a0).left=
        originalUpper k G F a0 a.val (n.val.val : Ambient a0).left :=
      hleft.symm.trans (congrArg (fun z : Ambient a0 =>
        originalUpper k G F a0 z (n.val.val : Ambient a0).left) haeq)
    exact (eLower_val (conjugationAction ((normal a0).subgroupOf H) h n)).trans
      (hcoord.trans hright.symm)
  exact TrialityOriginalNormalizerCoprimeR49.original_coprime_from_theta_normalizer
    k G F a0 D x representative himage FL hFL hcomm hupper FD series dualOperator
    hcov hrational t y0 sigma tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
    hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
    hpartition R chi theta sign htheta heq hunique hR phi period recognition hselected
    H hH eLower eLower_val eLower_action u huH m hperiod horder hgen Dm hproper

#check original_coprime_from_theta_coordinates
end Feit.TrialityOriginalNormalizerCoordinatesR49
