import Feit.VirtualMultiplicityReturnRealization
import Feit.VirtualMultiplicityScalarDeterminant
import Feit.VirtualDeterminantCorrection
import Feit.ProjectiveCochains

/-!
# The actual determinant of signed virtual multiplicity

The line below is constructed from the actual quotient Hom representations.
Its degree is the signed integer degree of that virtual character. Rationality
is imposed on every value of the original virtual character, and the scalar
statement uses literal quotient inflation, so cancellations do not weaken the
kernel condition. No return of the determinant is an input.
-/

noncomputable section
namespace Feit
open ProjectiveCochains

namespace VirtualCharacter

variable {G : Type*} [Group G] [Finite G]

theorem galois_eq_self_of_rational_values (h : BrauerRealisationInput G)
    (β : VirtualCharacter G) (hβ : ∀ g, ∃ a : ℚ, character β g = a)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) : galois h σ β = β := by
  apply galois_eq_self h σ β
  intro g
  obtain ⟨a, ha⟩ := hβ g
  have he : closureCharacter β g = algebraMap ℚ cyclotomicClosure a := by
    apply Subtype.ext
    simpa using ha
  rw [he, σ.commutes]

/-- Arbitrary signed degree, in the actual cyclotomic coefficient units. -/
theorem closureDeterminant_inverse_return (h : BrauerRealisationInput G)
    (β : VirtualCharacter G) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (ℓ : G →* ℂˣ) (hreturn : galois h σ β = twist β ℓ⁻¹) (g : G) :
    unitAction σ.toRingEquiv (closureDeterminant h β g) / closureDeterminant h β g =
      LinearCharacterGalois.closure ℓ g ^ (-degree β) := by
  have he := congrArg (fun f : G →* ℂˣ => (f g : ℂ))
    (show determinant (galois h σ β) = ℓ⁻¹ ^ degree β * determinant β by
      rw [hreturn, determinant_twist])
  rw [determinant_galois] at he
  apply Units.ext
  apply Subtype.ext
  simp only [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
    coe_unitAction]
  change (σ (closureDeterminant h β g : cyclotomicClosure) : ℂ) /
      ((closureDeterminant h β g : cyclotomicClosure) : ℂ) =
    (((LinearCharacterGalois.closure ℓ g : cyclotomicClosure) : ℂ) ^ (-degree β))
  rw [closureDeterminant_coe, LinearCharacterGalois.closure_coe, he]
  simp only [MonoidHom.mul_apply, MonoidHom.zpow_apply, MonoidHom.inv_apply,
    Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
  rw [mul_div_cancel_right₀ _ (Units.ne_zero _), inv_zpow, zpow_neg]

end VirtualCharacter

namespace VirtualMultiplicity

variable {G V : Type*} [Group G] [Finite G]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (N : Subgroup G) [N.Normal] (R : Representation ℂ G V)
  [Representation.IsIrreducible (R.comp N.subtype)]
  (hQ : BrauerRealisationInput (G ⧸ N))

/-- Fixed before any coefficient automorphism: the determinant of the actual
integral quotient multiplicity character. -/
def signedDeterminant (β : VirtualCharacter G) : (G ⧸ N) →* cyclotomicClosureˣ :=
  VirtualCharacter.closureDeterminant hQ (characterMap N R β)

@[simp] theorem signedDeterminant_one (β : VirtualCharacter G) :
    signedDeterminant N R hQ β 1 = 1 := map_one _

theorem signedDeterminant_isOfFinOrder (β : VirtualCharacter G) (q : G ⧸ N) :
    IsOfFinOrder (signedDeterminant N R hQ β q) :=
  (signedDeterminant N R hQ β).isOfFinOrder (isOfFinOrder_of_finite q)

/-- The actual ordinary return and rationality derive the determinant return
for the full signed multiplicity, without a degree-one restriction. -/
theorem signedDeterminant_return [Representation.IsIrreducible R]
    (hG : BrauerRealisationInput G) (β : VirtualCharacter G)
    (hβ : ∀ g, ∃ a : ℚ, VirtualCharacter.character β g = a)
    (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (ℓ : (G ⧸ N) →* ℂˣ)
    (hR : Irr.galoisConjugate hG σ (Irr.ofOrdinary (ordinaryRealization R)) =
      (Irr.ofOrdinary (ordinaryRealization R)).twist (ℓ.comp (QuotientGroup.mk' N)))
    (q : G ⧸ N) :
    unitAction σ.toRingEquiv (signedDeterminant N R hQ β q) /
        signedDeterminant N R hQ β q =
      LinearCharacterGalois.closure ℓ q ^ (-VirtualCharacter.degree (characterMap N R β)) := by
  apply VirtualCharacter.closureDeterminant_inverse_return
  exact characterMap_inverse_return_realization N hG R hQ σ ℓ hR β
    (VirtualCharacter.galois_eq_self_of_rational_values hG β hβ σ)

/-- The full quotient-kernel locus, with no restriction on the sign of the degree. -/
theorem signedDeterminant_inflate_scalar {H : Type*} [Group H]
    (π : G →* H) (hπ : Function.Surjective π) (β : VirtualCharacter H)
    (g : G) (hg : π g = 1) (a : cyclotomicClosureˣ)
    (hR : R g = ((a : cyclotomicClosure) : ℂ) • (1 : Module.End ℂ V)) :
    signedDeterminant N R hQ (VirtualCharacter.inflate π hπ β) (QuotientGroup.mk' N g) =
      a ^ (-VirtualCharacter.degree (characterMap N R (VirtualCharacter.inflate π hπ β))) := by
  apply Units.ext
  apply Subtype.ext
  change ((VirtualCharacter.closureDeterminant hQ
    (characterMap N R (VirtualCharacter.inflate π hπ β)) (QuotientGroup.mk' N g) :
      cyclotomicClosure) : ℂ) = _
  rw [VirtualCharacter.closureDeterminant_coe]
  let aC : ℂˣ := Units.map cyclotomicClosure.subtype.toMonoidHom a
  rw [determinant_characterMap_inflate_scalar N R π hπ β g hg aC hR]
  simp only [Units.val_zpow_eq_zpow_val]
  change (((a : cyclotomicClosure) : ℂ)⁻¹) ^ _ =
    (algebraMap cyclotomicClosure ℂ) ((a : cyclotomicClosure) ^ (-VirtualCharacter.degree
      (characterMap N R (VirtualCharacter.inflate π hπ β))))
  rw [map_zpow₀, inv_zpow, zpow_neg]
  rfl

end VirtualMultiplicity
end Feit
