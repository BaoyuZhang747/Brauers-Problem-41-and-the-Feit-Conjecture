import Feit.VirtualFiberProductTransport
import Feit.VirtualDeterminantGalois

/-! Galois action, scalar twists and determinants under the actual quotient isomorphism. -/

noncomputable section
namespace Feit.VirtualFiberProduct

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]

theorem pullbackVirtual_closureCharacter (e : G ≃* H) (v : VirtualCharacter H) (g : G) :
    VirtualCharacter.closureCharacter (pullbackVirtual e v) g =
      VirtualCharacter.closureCharacter v (e g) := by
  apply Subtype.ext
  simp only [VirtualCharacter.closureCharacter_coe, pullbackVirtual_character]

/-- The actual coefficient action commutes with pullback, independently of
the supplied choices of cyclotomic realization on the two isomorphic groups. -/
theorem pullbackVirtual_galois (e : G ≃* H)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v : VirtualCharacter H) :
    pullbackVirtual e (VirtualCharacter.galois hH σ v) =
      VirtualCharacter.galois hG σ (pullbackVirtual e v) := by
  apply VirtualCharacter.character_injective
  funext g
  rw [pullbackVirtual_character, VirtualCharacter.character_galois,
    VirtualCharacter.character_galois, pullbackVirtual_closureCharacter]

omit [Finite H] in
theorem pullbackVirtual_twist (e : G ≃* H) (v : VirtualCharacter H) (ℓ : H →* ℂˣ) :
    pullbackVirtual e (VirtualCharacter.twist v ℓ) =
      VirtualCharacter.twist (pullbackVirtual e v) (ℓ.comp e.toMonoidHom) := by
  apply VirtualCharacter.character_injective
  funext g
  rw [pullbackVirtual_character, VirtualCharacter.character_twist,
    VirtualCharacter.character_twist, pullbackVirtual_character]
  rfl

theorem pullbackIrr_determinant (e : G ≃* H) (χ : Irr H) :
    (pullbackIrr e χ).determinant = χ.determinant.comp e.toMonoidHom := by
  rw [pullbackIrr, Irr.determinant_ofOrdinary]
  ext g
  change LinearMap.det (χ.realization.representation (e g)) =
    LinearMap.det (χ.realization.representation (e g))
  rfl

/-- The determinant line transports to E by the same actual quotient map. -/
theorem pullbackVirtual_determinant (e : G ≃* H) (v : VirtualCharacter H) :
    VirtualCharacter.determinant (pullbackVirtual e v) =
      (VirtualCharacter.determinant v).comp e.toMonoidHom := by
  induction v using Finsupp.induction_linear with
  | zero => ext g; simp
  | add v w hv hw =>
    rw [pullbackVirtual_add, VirtualCharacter.determinant_add, hv, hw,
      VirtualCharacter.determinant_add]
    rfl
  | single χ n =>
    rw [pullbackVirtual_single, VirtualCharacter.determinant_single,
      VirtualCharacter.determinant_single, pullbackIrr_determinant]
    rfl

/-- A virtual return equation on the quotient remains exactly the same equation
on E after transporting both the virtual character and the actual line. -/
theorem pullbackVirtual_return (e : G ≃* H)
    (hG : BrauerRealisationInput G) (hH : BrauerRealisationInput H)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (v : VirtualCharacter H)
    (ℓ : H →* ℂˣ)
    (hv : VirtualCharacter.galois hH σ v = VirtualCharacter.twist v ℓ) :
    VirtualCharacter.galois hG σ (pullbackVirtual e v) =
      VirtualCharacter.twist (pullbackVirtual e v) (ℓ.comp e.toMonoidHom) := by
  rw [← pullbackVirtual_galois e hG hH, hv, pullbackVirtual_twist]

end Feit.VirtualFiberProduct
