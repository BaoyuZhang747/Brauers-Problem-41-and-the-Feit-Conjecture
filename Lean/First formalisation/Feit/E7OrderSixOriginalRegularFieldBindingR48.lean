import Feit.E7OrderSixOriginalRegularFieldR48
import Feit.CyclicAmbientEquivalenceR14
import Feit.VirtualCentralizerTheorem

/-! Bind the faithful order-six SAME regular/field representation to the
actual regular and odd subgroups. Their group identifications, normal-copy
identification and generation are primitive structural dictionaries. All
restricted character fields are derived from the original matrices and the
constructed odd representation. No field of the final extension is input. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixOriginalRegularFieldBindingR48
open Representation CyclicAutomorphismAmbient CyclicAutomorphismRepresentationR14

variable {H : Type} [Group H] [Finite H] (N : Subgroup H) [N.Normal]
  (phiH : MulAut H) (phiN : MulAut N)
  (M : Subgroup (Ambient phiH)) [M.Normal]
  (B : Subgroup (Ambient phiH)) (eN : N ≃* M) (eB : Ambient phiN ≃* B)
  (hN : ∀ n : N, (eN n : Ambient phiH)=SemidirectProduct.inl (n : H))
  (hBN : ∀ n : N, (eB (SemidirectProduct.inl n) : Ambient phiH)=SemidirectProduct.inl (n : H))
  (hBg : (eB (generatorElement phiN) : Ambient phiH)=generatorElement phiH)
  (hcover : normal phiH ⊔ B=⊤)
  (rho : Irr N) (hQ : rho.field=⊥) (d : ℕ)
  (R : Representation ℂ H (Fin d → ℂ))
  (hR : ∀ n : N, R.character (n : H)=rho n)
  (U : Representation ℂ (Ambient phiN) (Fin d → ℂ))
  (hU : ∀ n : N, U (SemidirectProduct.inl n)=R (n : H))
  (hUQ : characterField U.character=⊥)
  (E : Representation ℂ (Ambient phiH) (Fin d → ℂ)) [IsIrreducible E]
  (hE : ∀ g : H, E (SemidirectProduct.inl g)=R g)
  (hEg : E (generatorElement phiH)=U (generatorElement phiN))
  (K : IntermediateField ℚ ℂ) [NumberField K] (hK : K ≤ cyclotomicClosure)
  (hRK : characterField R.character ≤ K)
  (hA : BrauerRealisationInput (Ambient phiH))
  (hD : BrauerRealisationInput (normal phiH)) (hB : BrauerRealisationInput B)

include hN hBN hBg hcover hQ hR hU hUQ hE hEg hK hRK hA hD hB in
theorem original_constructed_regular_field : characterField E.character ≤ K := by
  let theta := VirtualFiberProduct.pullbackIrr eN.symm rho
  have htheta : theta.field=⊥ := (VirtualCentralizer.pullbackIrr_field eN.symm rho).trans hQ
  have hMD : M ≤ normal phiH := by
    intro x hx
    obtain ⟨n,hn⟩ := eN.surjective ⟨x,hx⟩
    have hh := congrArg Subtype.val hn
    rw [hN] at hh
    change SemidirectProduct.inl (n : H)=x at hh
    rw [← hh]
    exact (normalEquiv phiH (n : H)).property
  have hMB : M ≤ B := by
    intro x hx
    obtain ⟨n,hn⟩ := eN.surjective ⟨x,hx⟩
    have hh := congrArg Subtype.val hn
    rw [hN] at hh
    change SemidirectProduct.inl (n : H)=x at hh
    rw [← hh,← hBN]
    exact (eB (SemidirectProduct.inl n)).property
  have hEU (g : Ambient phiN) : E (eB g : Ambient phiH)=U g := by
    let F := E.comp (B.subtype.comp eB.toMonoidHom)
    apply LinearMap.ext
    intro v
    have hn (n : N) (v : Fin d → ℂ) :
        (LinearEquiv.refl ℂ (Fin d → ℂ)) (F (SemidirectProduct.inl n) v)=
          U (SemidirectProduct.inl n) ((LinearEquiv.refl ℂ (Fin d → ℂ)) v) := by
      change E (eB (SemidirectProduct.inl n) : Ambient phiH) v=U (SemidirectProduct.inl n) v
      rw [hBN,hE,hU]
    have hg (v : Fin d → ℂ) :
        (LinearEquiv.refl ℂ (Fin d → ℂ)) (F (generatorElement phiN) v)=
          U (generatorElement phiN) ((LinearEquiv.refl ℂ (Fin d → ℂ)) v) := by
      change E (eB (generatorElement phiN) : Ambient phiH) v=U (generatorElement phiN) v
      rw [hBg,hEg]
    exact CyclicAmbientEquivalenceR14.intertwines phiN F U (LinearEquiv.refl ℂ _) hn hg g v
  let O : OrdinaryIrreducibleCharacter (Ambient phiH) := ⟨d,E,inferInstance⟩
  let X : CharacterExtensions M theta := ⟨Irr.ofOrdinary O,by
    intro n
    obtain ⟨x,rfl⟩ := eN.surjective n
    simp only [theta,VirtualFiberProduct.pullbackIrr_apply,MulEquiv.symm_apply_apply]
    change E.character (eN x : Ambient phiH)=rho x
    rw [hN]
    change LinearMap.trace ℂ _ (E (SemidirectProduct.inl (x : H)))=rho x
    rw [hE]
    exact hR x⟩
  have hXD : (CharacterExtensions.restriction M theta (normal phiH) hMD X).val.field ≤ K := by
    have he : ((CharacterExtensions.restriction M theta (normal phiH) hMD X).val :
        normal phiH → ℂ) ∘ normalEquiv phiH=R.character := by
      funext g
      rw [Function.comp_apply,CharacterExtensions.restriction_apply,normalEquiv_val]
      change LinearMap.trace ℂ _ (E (SemidirectProduct.inl g))=LinearMap.trace ℂ _ (R g)
      rw [hE]
    have hf := congrArg characterField he
    rw [characterField_comp_eq_of_surjective _ _ (normalEquiv phiH).surjective] at hf
    exact hf.trans_le hRK
  have hXB : (CharacterExtensions.restriction M theta B hMB X).val.field ≤ K := by
    have he : ((CharacterExtensions.restriction M theta B hMB X).val : B → ℂ) ∘ eB=U.character := by
      funext g
      rw [Function.comp_apply,CharacterExtensions.restriction_apply]
      change LinearMap.trace ℂ _ (E (eB g : Ambient phiH))=LinearMap.trace ℂ _ (U g)
      rw [hEU]
    have hf := congrArg characterField he
    rw [characterField_comp_eq_of_surjective _ _ eB.surjective,hUQ] at hf
    exact hf.trans_le bot_le
  exact E7OrderSixOriginalRegularFieldR48.original_same_extension_field
    M theta (normal phiH) B hMD hMB hcover X K hK
    (htheta.trans_le bot_le) hA hD hB hXD hXB

end Feit.E7OrderSixOriginalRegularFieldBindingR48
