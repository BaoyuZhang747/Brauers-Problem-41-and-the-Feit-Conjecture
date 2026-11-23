import Feit.SplitDOriginalFullInertiaR38
import Feit.SplitDSameOriginalCarrierR38
import Feit.OrdinaryFieldCarterGlobalR33

/-! Literal field-factor transport for the same split-D original inertia.
The native HC output is transported without changing its selected character.
Its return equation is an intermediate theorem output, never a cited input. -/
noncomputable section
set_option Elab.async false
namespace Feit.SplitDOriginalFieldFactorR38
open CharacterExtensions

private theorem original_field_preimage
    {S Gamma A : Type*} [Group S] [Group Gamma] [Group A] [Finite A]
    (phi : MulAut S)
    (rho : Subgroup.zpowers phi × Gamma →* MulAut S)
    (hfield : ∀ z : Subgroup.zpowers phi, rho (z, 1) = (z : MulAut S))
    (E : S ⋊[rho] (Subgroup.zpowers phi × Gamma) ≃* A) :
    let q : A →* Subgroup.zpowers phi × Gamma :=
      SemidirectProduct.rightHom.comp E.symm.toMonoidHom
    let N := q.ker
    let e0 : A ⧸ N ≃* Subgroup.zpowers phi × Gamma :=
      QuotientGroup.quotientKerEquivOfSurjective q
        (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
    let i1 : Subgroup.zpowers phi →* A ⧸ N :=
      e0.symm.toMonoidHom.comp ((MonoidHom.id _).prod 1)
    ∃ eF : CyclicAutomorphismAmbient.Ambient phi ≃*
        CharacterExtensions.quotientPreimage N i1.range,
      ∀ a, (eF a : A) = E ⟨a.left, (a.right, 1)⟩ := by
  dsimp only
  let F : Subgroup.zpowers phi →* Subgroup.zpowers phi × Gamma :=
    (MonoidHom.id _).prod 1
  have hcompat (z : Subgroup.zpowers phi) :
      (MonoidHom.id S).comp ((Subgroup.zpowers phi).subtype z).toMonoidHom =
        (rho (F z)).toMonoidHom.comp (MonoidHom.id S) := by
    apply MonoidHom.ext
    intro s
    change (z : MulAut S) s = rho (z, 1) s
    rw [hfield]
  let lift : CyclicAutomorphismAmbient.Ambient phi →* A :=
    E.toMonoidHom.comp (SemidirectProduct.map (MonoidHom.id S) F hcompat)
  let q : A →* Subgroup.zpowers phi × Gamma :=
    SemidirectProduct.rightHom.comp E.symm.toMonoidHom
  let N := q.ker
  let e0 : A ⧸ N ≃* Subgroup.zpowers phi × Gamma :=
    QuotientGroup.quotientKerEquivOfSurjective q
      (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
  let i1 : Subgroup.zpowers phi →* A ⧸ N := e0.symm.toMonoidHom.comp F
  let B := CharacterExtensions.quotientPreimage N i1.range
  have hlift (a : CyclicAutomorphismAmbient.Ambient phi) : lift a ∈ B := by
    change QuotientGroup.mk' N (lift a) ∈ i1.range
    refine ⟨a.right, ?_⟩
    apply e0.injective
    change e0 (e0.symm (a.right, (1 : Gamma))) = q (lift a)
    rw [e0.apply_symm_apply]
    simp only [q, lift, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    rfl
  let k : CyclicAutomorphismAmbient.Ambient phi →* B :=
    { toFun := fun a => ⟨lift a, hlift a⟩
      map_one' := Subtype.ext (map_one lift)
      map_mul' := fun a b => Subtype.ext (map_mul lift a b) }
  have hk : Function.Bijective k := by
    constructor
    · intro a b hab
      have he := E.injective (congrArg Subtype.val hab)
      apply SemidirectProduct.ext
      · exact congrArg (fun z : S ⋊[rho] (Subgroup.zpowers phi × Gamma) => z.left) he
      · exact congrArg (fun z => z.right.1) he
    · intro b
      obtain ⟨z, hz⟩ := b.property
      have hq : q (b : A) = (z, 1) := by
        have hh := congrArg e0 hz
        change e0 (e0.symm (z, (1 : Gamma))) = q (b : A) at hh
        rw [e0.apply_symm_apply] at hh
        exact hh.symm
      refine ⟨⟨(E.symm (b : A)).left, z⟩, ?_⟩
      apply Subtype.ext
      change E ⟨(E.symm (b : A)).left, (z, 1)⟩ = (b : A)
      have he : (⟨(E.symm (b : A)).left, (z, 1)⟩ : S ⋊[rho] _) =
          E.symm (b : A) := by
        apply SemidirectProduct.ext
        · rfl
        · exact hq.symm
      exact (congrArg E he).trans (E.apply_symm_apply (b : A))
  exact ⟨MulEquiv.ofBijective k hk, fun _ => rfl⟩


-- Native intermediate only: Z and its returns are the single output of the
-- already proved OrdinaryFieldCarterGlobal toral/non-toral application.
-- They are never registered as additional cited inputs.
section FieldCharacter
variable {S Gamma A : Type*} [Group S] [Finite S] [Group Gamma]
  [Group A] [Finite A]
  (phi : MulAut S) (rho : Subgroup.zpowers phi × Gamma →* MulAut S)
  (hfield : ∀ z : Subgroup.zpowers phi, rho (z, 1) = (z : MulAut S))
  (E : S ⋊[rho] (Subgroup.zpowers phi × Gamma) ≃* A)

local notation "q" => SemidirectProduct.rightHom.comp E.symm.toMonoidHom
local notation "N" => MonoidHom.ker q
local notation "e0" => QuotientGroup.quotientKerEquivOfSurjective q
  (SemidirectProduct.rightHom_surjective.comp E.symm.surjective)
local notation "i1" => MonoidHom.comp (MulEquiv.toMonoidHom (MulEquiv.symm e0))
  (MonoidHom.prod (MonoidHom.id (Subgroup.zpowers phi)) (1 : Subgroup.zpowers phi →* Gamma))
local notation "E1" => MonoidHom.range i1
local notation "B1" => quotientPreimage N E1

set_option maxHeartbeats 800000 in
private theorem selected_field_returns
    (theta : Irr N) (Z : Irr (CyclicAutomorphismAmbient.Ambient phi))
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hthetaK : theta.field ≤ K) (alpha : cyclotomicClosureˣ)
    (hAmbient : BrauerRealisationInput (CyclicAutomorphismAmbient.Ambient phi))
    (hB1 : BrauerRealisationInput B1)
    (hreturns : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell : CyclicAutomorphismAmbient.Ambient phi ⧸
          CyclicAutomorphismAmbient.normal phi →* ℂˣ,
        Irr.galoisConjugate hAmbient sigma.val Z =
          Z.twist (ell.comp (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi))) ∧
        (ell (CyclicAutomorphismAmbient.generator phi) : ℂ) =
          ((sigma.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ))
    (a : Subgroup.zpowers phi ≃* E1)
    (eF : CyclicAutomorphismAmbient.Ambient phi ≃* B1)
    (Y1 : OnPreimage N theta E1)
    (hY : ∀ b : B1, Y1 b = Z (eF.symm b))
    (haRight : ∀ b : B1, a (eF.symm b).right = preimageMap N E1 b) :
    ∃ ell1 : (IntermediateField.restrict hK).fixingSubgroup → E1 →* ℂˣ,
      (∀ sigma,
        galois ((N).subgroupOf B1) (normalCharacter N theta B1
            (le_quotientPreimage N E1)) hB1 sigma.val
          (by rw [normalCharacter_field]
              exact ExtensionGaloisCocycleAction.fixes_theta N theta K hK hthetaK sigma)
          Y1 = (ell1 sigma).comp (preimageQuotientEquiv N E1).toMonoidHom • Y1) ∧
      (∀ sigma, ell1 sigma (a (CyclicAutomorphismAmbient.generatorAut phi)) =
        CyclotomicKummerCocycle.complexRatio alpha sigma.val) := by
  classical
  have hclosure (b : B1) : Y1.val.closureValue b = Z.closureValue (eF.symm b) := by
    apply Subtype.ext
    simpa only [Irr.closureValue_coe] using hY b
  let ell sigma := Classical.choose (hreturns sigma)
  let ell1 sigma : E1 →* ℂˣ :=
    ((ell sigma).comp (CyclicAutomorphismAmbient.quotientEquiv phi).symm.toMonoidHom).comp
      a.symm.toMonoidHom
  refine ⟨ell1, ?_, ?_⟩
  · intro sigma
    apply CharacterExtensions.ext
    intro b
    have hline :
        ((ell1 sigma).comp (preimageQuotientEquiv N E1).toMonoidHom)
            (QuotientGroup.mk' ((N).subgroupOf B1) b) =
          ell sigma (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) (eF.symm b)) := by
      change ell sigma ((CyclicAutomorphismAmbient.quotientEquiv phi).symm
        (a.symm (preimageMap N E1 b))) = _
      rw [← haRight b, a.symm_apply_apply]
      exact congrArg (ell sigma)
        ((CyclicAutomorphismAmbient.quotientEquiv phi).symm_apply_apply
          (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi) (eF.symm b)))
    have hv := congrArg
      (fun W : Irr (CyclicAutomorphismAmbient.Ambient phi) => W (eF.symm b))
      (Classical.choose_spec (hreturns sigma)).1
    have hv' := (Irr.galoisConjugate_apply hAmbient sigma.val Z (eF.symm b)).symm.trans
      (hv.trans (Irr.twist_apply Z
        ((ell sigma).comp (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi)))
        (eF.symm b)))
    have hg := CharacterExtensions.galois_apply ((N).subgroupOf B1)
      (normalCharacter N theta B1 (le_quotientPreimage N E1)) hB1 sigma.val
      (by rw [normalCharacter_field]
          exact ExtensionGaloisCocycleAction.fixes_theta N theta K hK hthetaK sigma)
      Y1 b
    have hleft := hg.trans
      (congrArg (fun z : cyclotomicClosure => (sigma.val z : ℂ)) (hclosure b))
    have hs := CharacterExtensions.smul_apply ((N).subgroupOf B1)
      (normalCharacter N theta B1 (le_quotientPreimage N E1))
      ((ell1 sigma).comp (preimageQuotientEquiv N E1).toMonoidHom) Y1 b
    have hright := hs.trans
      (congrArg₂ (fun (z : ℂˣ) (w : ℂ) => (z : ℂ) * w) hline (hY b))
    exact hleft.trans (hv'.trans hright.symm)
  · intro sigma
    apply Units.ext
    change (ell sigma ((CyclicAutomorphismAmbient.quotientEquiv phi).symm
      (a.symm (a (CyclicAutomorphismAmbient.generatorAut phi)))) : ℂ) = _
    rw [a.symm_apply_apply]
    have hg : (CyclicAutomorphismAmbient.quotientEquiv phi).symm
        (CyclicAutomorphismAmbient.generatorAut phi) =
          CyclicAutomorphismAmbient.generator phi :=
      (CyclicAutomorphismAmbient.quotientEquiv phi).symm_apply_apply
        (CyclicAutomorphismAmbient.generator phi)
    rw [hg]
    have hmap : (CyclotomicKummerCocycle.complexRatio alpha sigma.val : ℂ) =
        ((CyclotomicKummerCocycle.ratio alpha sigma.val : cyclotomicClosure) : ℂ) := rfl
    have hratio := congrArg (fun v : cyclotomicClosure => (v : ℂ))
      (CyclotomicKummerCocycle.ratio_val alpha sigma.val)
    exact (Classical.choose_spec (hreturns sigma)).2.trans (hmap.trans hratio).symm

set_option maxHeartbeats 1600000 in
include hfield in
/-- Transport the same native ordinary-f extension and its chosen quotient
return lines to the literal field-factor preimage in the original inertia. -/
theorem field_factor_extension
    (chi : Irr S) (theta : Irr N)
    (htheta : ∀ n : N, theta n = chi (E.symm (n : A)).left)
    (Z : Irr (CyclicAutomorphismAmbient.Ambient phi))
    (hZ : ∀ s, Z (SemidirectProduct.inl s) = chi s)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicClosure)
    (hthetaK : theta.field ≤ K) (alpha : cyclotomicClosureˣ)
    (hAmbient : BrauerRealisationInput (CyclicAutomorphismAmbient.Ambient phi))
    (hB1 : BrauerRealisationInput B1)
    (hreturns : ∀ sigma : (IntermediateField.restrict hK).fixingSubgroup,
      ∃ ell : CyclicAutomorphismAmbient.Ambient phi ⧸
          CyclicAutomorphismAmbient.normal phi →* ℂˣ,
        Irr.galoisConjugate hAmbient sigma.val Z =
          Z.twist (ell.comp (QuotientGroup.mk' (CyclicAutomorphismAmbient.normal phi))) ∧
        (ell (CyclicAutomorphismAmbient.generator phi) : ℂ) =
          ((sigma.val (alpha : cyclotomicClosure) / alpha : cyclotomicClosure) : ℂ)) :
    ∃ (a : Subgroup.zpowers phi ≃* E1)
      (eF : CyclicAutomorphismAmbient.Ambient phi ≃* B1),
      (∀ z, (a z : A ⧸ N) = (e0).symm (z, 1)) ∧
      (∀ s, (eF s : A) = E ⟨s.left, (s.right, 1)⟩) ∧
      ∃ Y1 : OnPreimage N theta E1,
        (∀ b : B1, Y1 b = Z (eF.symm b)) ∧
        ∃ ell1 : (IntermediateField.restrict hK).fixingSubgroup → E1 →* ℂˣ,
          (∀ sigma,
            galois ((N).subgroupOf B1) (normalCharacter N theta B1
                (le_quotientPreimage N E1)) hB1 sigma.val
              (by rw [normalCharacter_field]
                  exact ExtensionGaloisCocycleAction.fixes_theta N theta K hK hthetaK sigma)
              Y1 = (ell1 sigma).comp (preimageQuotientEquiv N E1).toMonoidHom • Y1) ∧
          (∀ sigma, ell1 sigma (a (CyclicAutomorphismAmbient.generatorAut phi)) =
            CyclotomicKummerCocycle.complexRatio alpha sigma.val) := by
  classical
  have hpreimage : ∃ eF : CyclicAutomorphismAmbient.Ambient phi ≃* B1,
      ∀ a, (eF a : A) = E ⟨a.left, (a.right, 1)⟩ :=
    original_field_preimage phi rho hfield E
  obtain ⟨eF, hEF⟩ := hpreimage
  have hi1 : Function.Injective i1 := by
    intro x y hxy
    have hp : (x, (1 : Gamma)) = (y, 1) := (e0).symm.injective hxy
    exact congrArg Prod.fst hp
  let a : Subgroup.zpowers phi ≃* E1 := MonoidHom.ofInjective hi1
  have ha (z : Subgroup.zpowers phi) : (a z : A ⧸ N) = (e0).symm (z, 1) := rfl
  have hcoords (b : B1) : E.symm (b : A) =
      ⟨(eF.symm b).left, ((eF.symm b).right, 1)⟩ := by
    have hh := congrArg E.symm (hEF (eF.symm b))
    simpa only [eF.apply_symm_apply, E.symm_apply_apply] using hh
  have hright (b : B1) : q (b : A) = ((eF.symm b).right, 1) :=
    congrArg SemidirectProduct.right (hcoords b)
  let Yval : Irr B1 := VirtualFiberProduct.pullbackIrr eF.symm Z
  have hnormal (n : (N).subgroupOf B1) :
      Yval (n : B1) = normalCharacter N theta B1 (le_quotientPreimage N E1) n := by
    rw [normalCharacter_apply, htheta]
    change VirtualFiberProduct.pullbackIrr eF.symm Z (n : B1) =
      chi (E.symm ((n : B1) : A)).left
    rw [VirtualFiberProduct.pullbackIrr_apply]
    have hn : q ((n : B1) : A) = 1 := n.property
    have hr : (eF.symm (n : B1)).right = 1 :=
      (congrArg Prod.fst (hright (n : B1))).symm.trans (congrArg Prod.fst hn)
    have he : eF.symm (n : B1) =
        SemidirectProduct.inl (E.symm ((n : B1) : A)).left := by
      apply SemidirectProduct.ext
      · exact (congrArg SemidirectProduct.left (hcoords (n : B1))).symm
      · exact hr
    rw [he]
    exact hZ _
  let Y1 : OnPreimage N theta E1 := ⟨Yval, hnormal⟩
  have hY (b : B1) : Y1 b = Z (eF.symm b) :=
    VirtualFiberProduct.pullbackIrr_apply eF.symm Z b
  have haRight (b : B1) : a (eF.symm b).right = preimageMap N E1 b := by
    apply Subtype.ext
    apply (e0).injective
    rw [ha]
    change (e0) ((e0).symm ((eF.symm b).right, (1 : Gamma))) = q (b : A)
    rw [(e0).apply_symm_apply]
    exact (hright b).symm
  obtain ⟨ell1, hreturn, hvalue⟩ :=
    selected_field_returns phi rho E theta Z K hK hthetaK alpha hAmbient hB1
      hreturns a eF Y1 hY haRight
  exact ⟨a, eF, ha, hEF, Y1, hY, ell1, hreturn, hvalue⟩
end FieldCharacter

end Feit.SplitDOriginalFieldFactorR38
