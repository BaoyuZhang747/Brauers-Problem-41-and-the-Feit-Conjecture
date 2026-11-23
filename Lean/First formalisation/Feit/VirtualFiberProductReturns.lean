import Feit.VirtualFiberProductTensor
import Feit.LinearCharacterGalois

/-! Literal coefficient return of the fibre tensor with the contragredient factor. -/

noncomputable section
namespace Feit.VirtualFiberProduct

variable {A B E : Type*} [Group A] [Group B] [Group E] [Finite A] [Finite B]
variable (πA : A →* E) (πB : B →* E)

/-- The actual cyclotomic trace of the tensor with the dual lower factor. -/
def tensorClosureValue (X0 : Irr A) (Y : Irr B) (d : Ambient πA πB) : cyclotomicClosure :=
  X0.closureValue d.val.1 * Y.closureValue d.val.2⁻¹

@[simp] theorem tensorClosureValue_coe (X0 : Irr A) (Y : Irr B) (d : Ambient πA πB) :
    (tensorClosureValue πA πB X0 Y d : ℂ) =
      (tensorRepresentation πA πB X0.realization.representation Y.realization.representation).character d := by
  rw [tensorRepresentation_character]
  change (tensorClosureValue πA πB X0 Y d : ℂ) =
    X0.realization.character d.val.1 * Y.realization.character d.val.2⁻¹
  simp [tensorClosureValue, X0.realization_character, Y.realization_character]

/-- The inverse on the lower return character is derived from the actual dual
representation and the group-homomorphism law at the inverse element. -/
theorem tensor_coefficient_return
    (hA : BrauerRealisationInput A) (hB : BrauerRealisationInput B)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (X0 : Irr A) (Y : Irr B) (u t : E →* ℂˣ)
    (hX : Irr.galoisConjugate hA σ X0 = X0.twist (u.comp πA))
    (hY : Irr.galoisConjugate hB σ Y = Y.twist (t.comp πB))
    (d : Ambient πA πB) :
    (σ (tensorClosureValue πA πB X0 Y d) : ℂ) =
      ((u * t⁻¹) (projection πA πB d) : ℂ) *
        (tensorRepresentation πA πB X0.realization.representation Y.realization.representation).character d := by
  have hx := congrArg (fun χ : Irr A => χ d.val.1) hX
  have hy := congrArg (fun θ : Irr B => θ d.val.2⁻¹) hY
  simp only [Irr.galoisConjugate_apply, Irr.twist_apply, MonoidHom.comp_apply] at hx hy
  rw [tensorClosureValue, map_mul]
  change (σ (X0.closureValue d.val.1) : ℂ) *
    (σ (Y.closureValue d.val.2⁻¹) : ℂ) = _
  rw [hx, hy, tensorRepresentation_character]
  change ((u (πA d.val.1) : ℂ) * X0 d.val.1) *
      ((t (πB d.val.2⁻¹) : ℂ) * Y d.val.2⁻¹) =
    ((u * t⁻¹) (projection πA πB d) : ℂ) *
      (X0.realization.character d.val.1 * Y.realization.character d.val.2⁻¹)
  rw [X0.realization_character, Y.realization_character]
  have hp : πB d.val.2 = projection πA πB d := (projection_eq_snd πA πB d).symm
  simp only [map_inv, hp, MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul,
    Units.val_inv_eq_inv_val]
  change ((u (projection πA πB d) : ℂ) * X0 d.val.1) *
      ((t (projection πA πB d) : ℂ)⁻¹ * Y d.val.2⁻¹) = _
  ring

/-- The pointwise tensor calculation gives an actual irreducible-character
return for any ordinary realization affording this tensor trace. -/
theorem tensor_irr_return
    (hA : BrauerRealisationInput A) (hB : BrauerRealisationInput B)
    (hD : BrauerRealisationInput (Ambient πA πB))
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (X0 : Irr A) (Y : Irr B) (u t : E →* ℂˣ)
    (hX : Irr.galoisConjugate hA σ X0 = X0.twist (u.comp πA))
    (hY : Irr.galoisConjugate hB σ Y = Y.twist (t.comp πB))
    (ρ : Irr (Ambient πA πB))
    (hρ : ∀ d, ρ d =
      (tensorRepresentation πA πB X0.realization.representation Y.realization.representation).character d) :
    Irr.galoisConjugate hD σ ρ = ρ.twist ((u * t⁻¹).comp (projection πA πB)) := by
  apply Irr.ext
  intro d
  have hc : ρ.closureValue d = tensorClosureValue πA πB X0 Y d := by
    apply Subtype.ext
    rw [Irr.closureValue_coe, tensorClosureValue_coe, hρ]
  rw [Irr.galoisConjugate_apply, hc,
    tensor_coefficient_return πA πB hA hB σ X0 Y u t hX hY,
    Irr.twist_apply, MonoidHom.comp_apply, hρ]

end Feit.VirtualFiberProduct
