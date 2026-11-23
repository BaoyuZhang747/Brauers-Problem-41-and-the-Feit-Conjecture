import Feit.IrrGaloisActions

/-! Actual restriction packets under the manuscript's cyclotomic coefficient
action. The finite character pairing is the natural-number dimension of an
actual intertwiner space, so every cyclotomic coefficient automorphism fixes
it. This derives constituent transport from literal value covariance.

The Eq. 6.3 consumer constructs the transformed upper character from its
canonical formula. No Brauer realization of that upper character is needed
here. The only realization input in the packet-image theorem defines the
existing coefficient permutation on actual lower irreducible characters.
No packet equality, constituent transport, or field conclusion is assumed. -/

noncomputable section
namespace Feit.OrdinaryCyclotomicPacketsR6
open scoped Classical BigOperators

variable {G N : Type*} [Group G] [Finite G] [Group N] [Finite N]
  (j : N →* G) (σ : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
  (θ θσ : Irr N) (ρ ρσ : Irr G)

/-- Literal coefficient transport of two actual irreducible characters
preserves their restriction multiplicity, without a realization input. -/
theorem pairing_eq_of_values
    (hθ : ∀ n : N, θσ n = (σ (θ.closureValue n) : ℂ))
    (hρ : ∀ g : G, ρσ g = (σ (ρ.closureValue g) : ℂ)) :
    characterInnerProduct (θσ : N → ℂ) ((ρσ : G → ℂ) ∘ j) =
      characterInnerProduct (θ : N → ℂ) ((ρ : G → ℂ) ∘ j) := by
  letI : Fintype N := Fintype.ofFinite N
  let m := Module.finrank ℂ (Representation.IntertwiningMap θ.realization.representation
    (ρ.realization.representation.comp j))
  have hnat (k : ℕ) : ((k : cyclotomicClosure) : ℂ) = (k : ℂ) :=
    map_natCast cyclotomicClosure.subtype k
  have hp : (Nat.card N : cyclotomicClosure)⁻¹ *
      ∑ n : N, ρ.closureValue (j n) * θ.closureValue n⁻¹ = (m : cyclotomicClosure) := by
    apply Subtype.ext
    simp only [IntermediateField.coe_mul, IntermediateField.coe_inv,
      IntermediateField.coe_sum, hnat, Irr.closureValue_coe]
    exact Irr.pairing_eq_finrank j θ ρ
  have hs := congrArg (fun z : cyclotomicClosure => (σ z : ℂ)) hp
  simp only [map_mul, map_inv₀, map_natCast, map_sum,
    IntermediateField.coe_mul, IntermediateField.coe_inv,
    IntermediateField.coe_sum, hnat] at hs
  calc
    _ = (m : ℂ) := by
      unfold characterInnerProduct
      simpa only [Function.comp_apply, hθ, hρ] using hs
    _ = _ := (Irr.pairing_eq_finrank j θ ρ).symm

/-- Actual lying-above is invariant under simultaneous coefficient values. -/
theorem liesAbove_iff_of_values
    (hθ : ∀ n : N, θσ n = (σ (θ.closureValue n) : ℂ))
    (hρ : ∀ g : G, ρσ g = (σ (ρ.closureValue g) : ℂ)) :
    Irr.LiesAbove j θσ ρσ ↔ Irr.LiesAbove j θ ρ := by
  unfold Irr.LiesAbove
  rw [pairing_eq_of_values j σ θ θσ ρ ρσ hθ hρ]

/-- The coefficient image of the actual constituent set is the constituent
set of the actual transformed upper character. The upper value covariance
is the exact formula identity supplied by the canonical-character consumer. -/
theorem packet_image_of_values (hN : BrauerRealisationInput N)
    (hρ : ∀ g : G, ρσ g = (σ (ρ.closureValue g) : ℂ)) :
    Irr.galoisConjugate hN σ '' {θ : Irr N | Irr.LiesAbove j θ ρ} =
      {θ : Irr N | Irr.LiesAbove j θ ρσ} := by
  ext θσ
  constructor
  · rintro ⟨θ, hθ, rfl⟩
    exact (liesAbove_iff_of_values j σ θ (Irr.galoisConjugate hN σ θ) ρ ρσ
      (Irr.galoisConjugate_apply hN σ θ) hρ).mpr hθ
  · intro hθσ
    obtain ⟨θ, rfl⟩ := (Irr.galoisEquiv hN σ).surjective θσ
    refine ⟨θ, ?_, rfl⟩
    exact (liesAbove_iff_of_values j σ θ (Irr.galoisConjugate hN σ θ) ρ ρσ
      (Irr.galoisConjugate_apply hN σ θ) hρ).mp hθσ

end Feit.OrdinaryCyclotomicPacketsR6
