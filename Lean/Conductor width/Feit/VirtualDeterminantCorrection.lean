import Feit.VirtualDeterminantGalois
import Feit.LinearCharacterGalois

/-!
# The single determinant correction

The correcting line is the determinant of the already constructed virtual
character. It is chosen before any coefficient automorphism. The algebraic
return identity is proved here on actual characters and actual linear lines.
-/

noncomputable section
open scoped IsMulCommutative
namespace Feit
namespace VirtualCharacter

variable {G : Type*} [Group G] [Finite G]

theorem determinant_galois_eq_coefficient (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v : VirtualCharacter G) :
    determinant (galois h σ v) = LinearCharacterGalois.coefficient σ (determinant v) := by
  ext g
  rw [determinant_galois, LinearCharacterGalois.coefficient_coe]
  congr 2
  apply Subtype.ext
  rw [closureDeterminant_coe, LinearCharacterGalois.closure_coe]

/-- The determinant inherits precisely the degree-one inverse return. -/
theorem determinant_inverse_return (h : BrauerRealisationInput G)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v : VirtualCharacter G)
    (hv : degree v = 1) (u t : G →* ℂˣ)
    (hreturn : galois h σ v = twist v (u * t⁻¹)⁻¹) :
    LinearCharacterGalois.coefficient σ (determinant v) =
      determinant v * u⁻¹ * t := by
  rw [← determinant_galois_eq_coefficient h, hreturn,
    determinant_twist_of_degree_one v hv]
  ext g
  simp only [MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul,
    Units.val_inv_eq_inv_val]
  field_simp

end VirtualCharacter

namespace LinearCharacterGalois

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

theorem coefficient_comp (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : H →* ℂˣ) (π : G →* H) :
    coefficient σ (ℓ.comp π) = (coefficient σ ℓ).comp π := by
  ext g
  rw [coefficient_coe]
  change (σ (closure (ℓ.comp π) g : cyclotomicClosure) : ℂ) =
    (σ (closure ℓ (π g) : cyclotomicClosure) : ℂ)
  congr 2

end LinearCharacterGalois

namespace VirtualDeterminant

variable {A E : Type*} [Group A] [Group E] [Finite A] [Finite E]

/-- Correcting by the fixed determinant changes the upper return from u to t. -/
theorem corrected_return (hA : BrauerRealisationInput A) (hE : BrauerRealisationInput E)
    (π : A →* E) (X0 : Irr A) (v : VirtualCharacter E)
    (hv : VirtualCharacter.degree v = 1)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (u t : E →* ℂˣ)
    (hX : Irr.galoisConjugate hA σ X0 = X0.twist (u.comp π))
    (hreturn : VirtualCharacter.galois hE σ v =
      VirtualCharacter.twist v (u * t⁻¹)⁻¹) :
    Irr.galoisConjugate hA σ (X0.twist ((VirtualCharacter.determinant v).comp π)) =
      (X0.twist ((VirtualCharacter.determinant v).comp π)).twist (t.comp π) := by
  rw [LinearCharacterGalois.galoisConjugate_twist, hX,
    LinearCharacterGalois.coefficient_comp,
    VirtualCharacter.determinant_inverse_return hE σ v hv u t hreturn,
    Irr.twist_twist, Irr.twist_twist]
  congr 1
  apply MonoidHom.ext
  intro a
  apply Units.ext
  simp only [MonoidHom.mul_apply, MonoidHom.comp_apply, MonoidHom.inv_apply,
    Units.val_mul, Units.val_inv_eq_inv_val]
  field_simp

/-- The same determinant corrects every automorphism in an arbitrary family. -/
theorem exists_single_correction {B : Type*} [Group B] [Finite B]
    (hA : BrauerRealisationInput A) (hB : BrauerRealisationInput B)
    (hE : BrauerRealisationInput E) (πA : A →* E) (πB : B →* E)
    (X0 : Irr A) (Y : Irr B) (v : VirtualCharacter E)
    (hv : VirtualCharacter.degree v = 1)
    (F : Set (cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure))
    (hreturns : ∀ σ ∈ F, ∃ u t : E →* ℂˣ,
      Irr.galoisConjugate hA σ X0 = X0.twist (u.comp πA) ∧
      Irr.galoisConjugate hB σ Y = Y.twist (t.comp πB) ∧
      VirtualCharacter.galois hE σ v = VirtualCharacter.twist v (u * t⁻¹)⁻¹) :
    ∃ ℓ : E →* ℂˣ, ∀ σ ∈ F, ∃ t : E →* ℂˣ,
      Irr.galoisConjugate hA σ (X0.twist (ℓ.comp πA)) =
        (X0.twist (ℓ.comp πA)).twist (t.comp πA) ∧
      Irr.galoisConjugate hB σ Y = Y.twist (t.comp πB) := by
  refine ⟨VirtualCharacter.determinant v, ?_⟩
  intro σ hσ
  obtain ⟨u, t, hX, hY, hreturn⟩ := hreturns σ hσ
  exact ⟨t, corrected_return hA hE πA X0 v hv σ u t hX hreturn, hY⟩

end VirtualDeterminant
end Feit
