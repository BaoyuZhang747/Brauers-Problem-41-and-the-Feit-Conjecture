import Feit.TrialityOriginalNormalizerCoordinatesR49

/-! The original chosen-theta pair structure identifies its normal
intersection with the SAME finite Levi image. Injectivity of fixedMap
then constructs the exact lower equivalence and its literal coordinates.
No lower equivalence/intersection/supplement outcome is a premise. The
original structural, series and selected-actor inputs remain explicit. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.TrialityOriginalLowerEquivalenceR49
open AlgebraicSchemeActionR8 GroupSchemeFixedPointActionR8
open GroupSchemeNormTransportR12 FiniteModelFixedInclusionR12
open GroupSchemeInnerEndR12 GroupSchemeImageNormalizerR8
open CyclicAutomorphismAmbient E6O7AlgebraicSeriesPairR45
open TrialityCoprimeOriginalPairSeedR45 TrialityOriginalFullRealizationR48
open TrialityCoprimeOriginalComplementR45 VirtualFiberProduct CharacterExtensions

def original_lower_coordinates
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
 :
    {eLower : (normal a0).subgroupOf H ≃* fixedPoints k FL //
      ∀ n : (normal a0).subgroupOf H,
        (fixedMap k (D.inclusion x) FL F hFL) (eLower n)=
          (n.val.val : Ambient a0).left} := by
  classical
  have hchi : Irr.automorphism a0 chi=chi := by
    rw [hselected]
    exact (CyclicCharacterStabilizerR12.selected_data phi chi).2.2.2
  have hstructure := TrialityOriginalPairStructureR46.original_theta_pair_structure
    k G F a0 D x representative himage FL hFL hcomm hupper FD series dualOperator
    hcov hrational t y0 sigma tauL hrep hsquare hTauDominant hLeviReduced z hz hdual
    hinner q hq iDual Lstar qstar hqstar quotientDual hfaithful hcentral htransport
    hpartition R chi theta sign hchi htheta heq hunique hR
  let f := fixedMap k (D.inclusion x) FL F hFL
  have hintersection : H ⊓ normal a0=
      Subgroup.map (SemidirectProduct.inl : fixedPoints k F →* Ambient a0) f.range := by
    rw [hH]
    exact hstructure.2.1
  let g : fixedPoints k FL →* (normal a0).subgroupOf H :=
    { toFun := fun b =>
        ⟨⟨SemidirectProduct.inl (f b),
          ((le_of_eq hintersection.symm)
            (show SemidirectProduct.inl (f b)∈Subgroup.map
              (SemidirectProduct.inl : fixedPoints k F →* Ambient a0) f.range from
                ⟨f b,⟨b,rfl⟩,rfl⟩)).1⟩,
          SemidirectProduct.rightHom_inl _⟩
      map_one' := by
        apply Subtype.ext
        apply Subtype.ext
        change (SemidirectProduct.inl (f 1) : Ambient a0)=1
        rw [map_one,map_one]
      map_mul' := by
        intro b c
        apply Subtype.ext
        apply Subtype.ext
        change (SemidirectProduct.inl (f (b*c)) : Ambient a0)=
          SemidirectProduct.inl (f b)*SemidirectProduct.inl (f c)
        rw [map_mul,map_mul] }
  have hginj : Function.Injective g := by
    intro b c h
    apply fixedMap_injective k (D.inclusion x) FL F hFL
    exact congrArg (fun n : (normal a0).subgroupOf H => (n.val.val : Ambient a0).left) h
  have hgsurj : Function.Surjective g := by
    intro n
    have hn : n.val.val∈H ⊓ normal a0 := ⟨n.val.property,n.property⟩
    have hl : n.val.val∈Subgroup.map
        (SemidirectProduct.inl : fixedPoints k F →* Ambient a0) f.range :=
      (le_of_eq hintersection) hn
    rcases hl with ⟨a,⟨b,hfb⟩,ha⟩
    refine ⟨b,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (SemidirectProduct.inl (f b) : Ambient a0)=n.val.val
    exact (congrArg (SemidirectProduct.inl : fixedPoints k F → Ambient a0) hfb).trans ha
  let e : fixedPoints k FL ≃* (normal a0).subgroupOf H := MulEquiv.ofBijective g ⟨hginj,hgsurj⟩
  refine ⟨e.symm,?_⟩
  intro n
  exact congrArg (fun z : (normal a0).subgroupOf H => (z.val.val : Ambient a0).left)
    (e.apply_symm_apply n)

set_option pp.maxSteps 20000 in
#check original_lower_coordinates
end Feit.TrialityOriginalLowerEquivalenceR49
