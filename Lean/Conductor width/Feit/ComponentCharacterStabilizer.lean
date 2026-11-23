import Feit.ComponentTensorNormalization
import Feit.WreathStabilizerImage

/-!
# The actual component image stabilizes the recovered character

The point-stabilizer component image is contained in the literal automorphism
stabilizer of the base factor. The finite-factor endpoint constructs the
irreducible factors from the inflated character, so neither factor existence
nor the required stabilizer inclusion is an input.
-/

noncomputable section

namespace Feit

namespace OrdinaryIrreducibleCharacter

variable {T : Type*} [Group T]

/-- The actual subgroup of automorphisms fixing the trace character. -/
def automorphismStabilizer (χ : OrdinaryIrreducibleCharacter T) : Subgroup (MulAut T) where
  carrier := {a | ∀ t, χ.character (a t) = χ.character t}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb t := (ha (b t)).trans (hb t)
  inv_mem' {a} ha t := by
    simpa using (ha (a⁻¹ t)).symm

@[simp]
theorem mem_automorphismStabilizer (χ : OrdinaryIrreducibleCharacter T) (a : MulAut T) :
    a ∈ χ.automorphismStabilizer ↔ ∀ t, χ.character (a t) = χ.character t := Iff.rfl

end OrdinaryIrreducibleCharacter

namespace ComponentTensorNormalization

open PermutationWreathProduct

universe u

variable {S T I N A : Type u} [Group S] [Finite S] [IsSimpleGroup S]
  [Group T] [Finite T] [Group N] [Group A] [Fintype I] [DecidableEq I]
  (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x * y ≠ y * x)
  (F : (I → T) →* N) (hF : Function.Surjective F)
  (φ : N →* (I → S)) (hc : φ.ker ≤ Subgroup.center N)
  (hcompat : φ.comp F = UniversalProductCoordinates.productProjection C)
  (r : A →* MulAut N)

include hF in
/-- The actual coordinate image fixes the base factor. This follows by
specializing the proved factor-transport identity to the point stabilizer. -/
theorem coordinateImage_le_character_stabilizer
    (θ : OrdinaryIrreducibleCharacter N)
    (hθ : ∀ a n, θ.character (r a n) = θ.character n)
    (χ : I → OrdinaryIrreducibleCharacter T)
    (hχ : ∀ x, θ.character (F x) = tensorProductCharacter χ x) (i₀ : I) :
    coordinateImage ((ComponentWreathEmbedding.wreathHom C hna F φ hc hcompat).comp r) i₀ ≤
      (χ i₀).automorphismStabilizer := by
  rintro a ⟨b, rfl⟩ t
  have hb : permutation C hna F φ hc hcompat r b.val i₀ = i₀ := b.property
  have h := factor_transport C hna F hF φ hc hcompat r θ hθ χ hχ b.val i₀ t
  rw [hb] at h
  exact h

include hF in
/-- The normalized wreath homomorphism has all its coefficients in the
actual stabilizer of the common character. -/
theorem normalizedHom_range_le_character_stabilizer
    (θ : OrdinaryIrreducibleCharacter N)
    (hθ : ∀ a n, θ.character (r a n) = θ.character n)
    (χ : I → OrdinaryIrreducibleCharacter T)
    (hχ : ∀ x, θ.character (F x) = tensorProductCharacter χ x)
    (i₀ : I) (transport : I → A)
    (htransport : ∀ i, permutation C hna F φ hc hcompat r (transport i) i₀ = i) :
    (normalizedHom ((ComponentWreathEmbedding.wreathHom C hna F φ hc hcompat).comp r)
      (basepointComponentTransport (component C hna F φ hc hcompat r) i₀ transport)).range ≤
        coefficientSubgroup (χ i₀).automorphismStabilizer := by
  rintro a ⟨b, rfl⟩ i t
  rw [normalizedHom_left]
  exact normalized_components_fix_character C hna F hF φ hc hcompat r
    θ hθ χ hχ i₀ transport htransport b i t

end ComponentTensorNormalization

namespace ComponentTensorNormalization

/-- For an actual finite component cover, construct the tensor factors and
derive the stabilizer and normalization statements together. -/
theorem exists_normalized_factors
    {S T N A : Type} [Group S] [Finite S] [IsSimpleGroup S]
    [Group T] [Finite T] [Group N] [Group A] (n : ℕ)
    (C : UniversalPerfectCentralCover T S) (hna : ∃ x y : S, x * y ≠ y * x)
    (F : (Fin n → T) →* N) (hF : Function.Surjective F)
    (φ : N →* (Fin n → S)) (hc : φ.ker ≤ Subgroup.center N)
    (hcompat : φ.comp F = UniversalProductCoordinates.productProjection C)
    (r : A →* MulAut N) (θ : OrdinaryIrreducibleCharacter N)
    (hθ : ∀ a x, θ.character (r a x) = θ.character x)
    (i₀ : Fin n) (transport : Fin n → A)
    (htransport : ∀ i, permutation C hna F φ hc hcompat r (transport i) i₀ = i) :
    ∃ χ : Fin n → OrdinaryIrreducibleCharacter T,
      (∀ x, θ.character (F x) = tensorProductCharacter χ x) ∧
      PermutationWreathProduct.coordinateImage
        ((ComponentWreathEmbedding.wreathHom C hna F φ hc hcompat).comp r) i₀ ≤
          (χ i₀).automorphismStabilizer ∧
      (∀ i t, (χ i).character
        (basepointComponentTransport (component C hna F φ hc hcompat r) i₀ transport i t) =
          (χ i₀).character t) ∧
      (∀ a i t, (χ i₀).character (normalizedComponentMap
        (permutation C hna F φ hc hcompat r) (component C hna F φ hc hcompat r)
        i₀ transport a i t) = (χ i₀).character t) := by
  obtain ⟨χ, hχ⟩ := exists_fin_external_character_factors n (fun _ => T) (θ.pullback F hF)
  have hchars : ∀ x, θ.character (F x) = tensorProductCharacter χ x :=
    fun x => congrFun hχ x
  exact ⟨χ, hchars,
    coordinateImage_le_character_stabilizer C hna F hF φ hc hcompat r θ hθ χ hchars i₀,
    transported_factors_equal C hna F hF φ hc hcompat r θ hθ χ hchars i₀ transport htransport,
    normalized_components_fix_character C hna F hF φ hc hcompat r θ hθ χ hchars
      i₀ transport htransport⟩

end ComponentTensorNormalization

end Feit
