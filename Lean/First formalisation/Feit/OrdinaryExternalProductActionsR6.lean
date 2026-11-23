import Feit.OrdinaryExternalProductIrrR6
import Feit.TensorCharacterNormalization
import Feit.OrdinaryCharacterAction
import Feit.OrdinaryTwistDeterminant
import Feit.IrrGaloisActions

/-! The literal product character detects both irreducible factors and
commutes with actual automorphisms, twists and coefficient Galois action.
This is used to retain the actual factors in the marked Levi return join. -/

noncomputable section
namespace Feit.OrdinaryExternalProductActionsR6
open OrdinaryExternalProductIrrR6
variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]

theorem product_eq_iff (chi chi' : Irr G) (eta eta' : Irr H) :
    product chi eta=product chi' eta' ↔ chi=chi' ∧ eta=eta' := by
  constructor
  · intro he
    have hc := OrdinaryIrreducibleCharacter.character_eq_of_nonzero_scalar_mul_eq
      chi.realization chi'.realization (eta.degree:ℂ) (eta'.degree:ℂ)
      (Nat.cast_ne_zero.mpr eta.degree_pos.ne') (fun g => by
        have hv := congrArg (fun z : Irr (G×H) => z (g,1)) he
        simpa only [product_apply,Irr.apply_one,chi.realization_character,
          chi'.realization_character,mul_comm] using hv)
    have hd := OrdinaryIrreducibleCharacter.character_eq_of_nonzero_scalar_mul_eq
      eta.realization eta'.realization (chi.degree:ℂ) (chi'.degree:ℂ)
      (Nat.cast_ne_zero.mpr chi.degree_pos.ne') (fun g => by
        have hv := congrArg (fun z : Irr (G×H) => z (1,g)) he
        simpa only [product_apply,Irr.apply_one,eta.realization_character,
          eta'.realization_character] using hv)
    refine ⟨Irr.ext (fun g => ?_),Irr.ext (fun g => ?_)⟩
    · simpa only [chi.realization_character,chi'.realization_character] using congrFun hc g
    · simpa only [eta.realization_character,eta'.realization_character] using congrFun hd g
  · rintro ⟨rfl,rfl⟩; rfl

theorem automorphism_product (a : MulAut G) (b : MulAut H) (chi : Irr G) (eta : Irr H) :
    Irr.automorphism (a.prodCongr b) (product chi eta)=
      product (Irr.automorphism a chi) (Irr.automorphism b eta) := by
  apply Irr.ext
  rintro ⟨g,h⟩
  simp only [Irr.automorphism_apply,product_apply]
  change product chi eta (a.symm g,b.symm h)=chi (a.symm g)*eta (b.symm h)
  exact product_apply _ _ _ _

theorem twist_product (chi : Irr G) (eta : Irr H) (ell : G →* ℂˣ) (mu : H →* ℂˣ) :
    (product chi eta).twist ((ell.comp (MonoidHom.fst G H)) *
      (mu.comp (MonoidHom.snd G H)))=product (chi.twist ell) (eta.twist mu) := by
  apply Irr.ext
  rintro ⟨g,h⟩
  simp only [Irr.twist_apply,product_apply,MonoidHom.mul_apply,
    MonoidHom.comp_apply,Units.val_mul]
  change ((ell g:ℂ)*(mu h:ℂ))*(chi g*eta h)=((ell g:ℂ)*chi g)*((mu h:ℂ)*eta h)
  ring

theorem closureValue_product (chi : Irr G) (eta : Irr H) (g : G) (h : H) :
    (product chi eta).closureValue (g,h)=chi.closureValue g*eta.closureValue h := by
  apply Subtype.ext
  simp only [IntermediateField.coe_mul,Irr.closureValue_coe,product_apply]

theorem galois_product (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H)
    (hGH : BrauerRealisationInput (G×H))
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (chi : Irr G) (eta : Irr H) :
    Irr.galoisConjugate hGH sigma (product chi eta)=
      product (Irr.galoisConjugate hG sigma chi) (Irr.galoisConjugate hH sigma eta) := by
  apply Irr.ext
  rintro ⟨g,h⟩
  simp only [Irr.galoisConjugate_apply,product_apply,closureValue_product,map_mul]
  rfl

end Feit.OrdinaryExternalProductActionsR6
