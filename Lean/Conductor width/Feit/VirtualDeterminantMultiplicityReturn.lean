import Feit.VirtualMultiplicityReturnRealization
import Feit.VirtualFiberProductReturns
import Feit.VirtualFiberProductGaloisTransport
import Feit.VirtualFiberProductMultiplicity
import Feit.CyclicExtensionTorsor

/-!
# The source fibre product gives the required virtual Galois return

The normal irreducibility, coordinate realization, actual tensor return,
quotient Hom transformation and transport back to E are all derived here.
The common quotient is an arbitrary finite group.
-/

noncomputable section
namespace Feit.VirtualFiberProduct

variable {A B E : Type*} [Group A] [Group B] [Group E]
  [Finite A] [Finite B] [Finite E]

theorem tensorMultiplicity_inverse_return
    (πA : A →* E) (πB : B →* E)
    (surjA : Function.Surjective πA) (surjB : Function.Surjective πB)
    (χ : Irr πA.ker) (θ : Irr πB.ker) (X0 : Irr A) (Y : Irr B)
    (extX : ∀ n : πA.ker, X0 n.val = χ n)
    (extY : ∀ m : πB.ker, Y m.val = θ m)
    (hA : BrauerRealisationInput A) (hB : BrauerRealisationInput B)
    (hD : BrauerRealisationInput (Ambient πA πB))
    (hQ : BrauerRealisationInput (Ambient πA πB ⧸ normal πA πB))
    (hE : BrauerRealisationInput E)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (u t : E →* ℂˣ)
    (hX : Irr.galoisConjugate hA σ X0 = X0.twist (u.comp πA))
    (hY : Irr.galoisConjugate hB σ Y = Y.twist (t.comp πB))
    (β : VirtualCharacter (Ambient πA πB))
    (hβ : VirtualCharacter.galois hD σ β = β) :
    VirtualCharacter.galois hE σ
        (tensorMultiplicity πA πB surjA surjB χ θ
          X0.realization.representation Y.realization.representation
          (fun n => (congrFun X0.realization_character n.val).trans (extX n))
          (fun m => (congrFun Y.realization_character m.val).trans (extY m)) β) =
      VirtualCharacter.twist
        (tensorMultiplicity πA πB surjA surjB χ θ
          X0.realization.representation Y.realization.representation
          (fun n => (congrFun X0.realization_character n.val).trans (extX n))
          (fun m => (congrFun Y.realization_character m.val).trans (extY m)) β)
        (u * t⁻¹)⁻¹ := by
  let N := normal πA πB
  let R := tensorRepresentation πA πB X0.realization.representation Y.realization.representation
  let hnormal : Representation.IsIrreducible (R.comp N.subtype) :=
    tensor_normal_irreducible_of_extensions πA πB χ θ _ _
      (fun n => (congrFun X0.realization_character n.val).trans (extX n))
      (fun m => (congrFun Y.realization_character m.val).trans (extY m))
  let := hnormal
  let := (Representation.irreducible_iff_isSimpleModule_asModule (R.comp N.subtype)).mp hnormal
  let := IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) (Representation.asModule (R.comp N.subtype))
  let := (Representation.asModuleEquiv (R.comp N.subtype)).symm.toEquiv.nontrivial
  let : Representation.IsIrreducible R :=
    CyclicIrreducibleExtension.irreducible_of_restriction N R
  let e := quotientEquiv πA πB surjA surjB
  let ℓ := (u * t⁻¹).comp e.toMonoidHom
  have hρ : Irr.galoisConjugate hD σ (Irr.ofOrdinary (ordinaryRealization R)) =
      (Irr.ofOrdinary (ordinaryRealization R)).twist (ℓ.comp (QuotientGroup.mk' N)) := by
    have hl : ℓ.comp (QuotientGroup.mk' N) = (u * t⁻¹).comp (projection πA πB) := by
      ext d
      rfl
    rw [hl]
    apply tensor_irr_return πA πB hA hB hD σ X0 Y u t hX hY
    intro d
    exact congrFun (ordinaryRealization_character R) d
  have hv := VirtualMultiplicity.characterMap_inverse_return_realization
    N hD R hQ σ ℓ hρ β hβ
  have hp := pullbackVirtual_return e.symm hE hQ σ
    (VirtualMultiplicity.characterMap N R β) ℓ⁻¹ hv
  have hl : ℓ⁻¹.comp e.symm.toMonoidHom = (u * t⁻¹)⁻¹ := by
    ext x
    simp [ℓ]
  rw [hl] at hp
  exact hp

end Feit.VirtualFiberProduct
