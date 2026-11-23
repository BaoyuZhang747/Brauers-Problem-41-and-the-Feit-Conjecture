import Feit.ConductorWidthMonomialDegree
import Feit.ConductorWidthMonomialCharacterField
import Feit.ConductorWidthBinaryRank
import Feit.ConductorWidthFields

/-! # The actual Galois group's generator rank

The square of each automorphism fixes every Gauss-product generator.
Thus the actual Galois group is elementary abelian of exponent two;
its proved order and binary generator rank give the exact answer.
-/

noncomputable section
namespace Feit.ConductorWidth.Monomial

open scoped BigOperators Function

variable {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ)
  [∀ i, Fact (p i).Prime] [NeZero (∏ i, p i)]
  (hcop : Pairwise (Nat.Coprime on p)) (B : Submodule (ZMod 2) (I → ZMod 2))

include hcop

theorem primeCode_galois_sq (hodd : ∀ i, p i ≠ 2)
    (σ : characterField (primeCodeCharacter p B) ≃ₐ[ℚ]
      characterField (primeCodeCharacter p B)) : σ ^ 2 = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply IntermediateField.algHom_ext_of_eq_adjoin ℚ
    (primeCode_characterField_eq_gaussProductField p hcop B hodd)
  rintro x ⟨b, rfl⟩
  let F := characterField (primeCodeCharacter p B)
  let a : F := ⟨binaryProduct (gaussFactor p hcop) (b : I → ZMod 2),
    (primeCode_characterField_eq_gaussProductField p hcop B hodd).ge
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self b))⟩
  have hsq : a ^ 2 ∈ (⊥ : IntermediateField ℚ F) := by
    have h := Feit.ConductorWidthBinaryField.product_sq_mem_bot
      (gaussFactor p hcop) (gaussFactor_sq_mem_bot p hcop hodd) (b : I → ZMod 2)
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp h
    exact IntermediateField.mem_bot.mpr ⟨r, Subtype.ext hr⟩
  change σ (σ a) = a
  rcases Feit.ConductorWidthSquareSigns.apply_eq_or_eq_neg hsq σ with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg]

open scoped IsMulCommutative in
/-- Exact minimum number of generators of the actual character-field Galois group. -/
theorem primeCode_galois_rank (hodd : ∀ i, p i ≠ 2) :
    letI := field_finiteDimensional (primeCode_hasConductor p hcop B hodd)
    Group.rank (characterField (primeCodeCharacter p B) ≃ₐ[ℚ]
      characterField (primeCodeCharacter p B)) = Module.finrank (ZMod 2) B := by
  letI := field_finiteDimensional (primeCode_hasConductor p hcop B hodd)
  letI := field_isAbelianGalois (primeCode_hasConductor p hcop B hodd)
  apply Code.elementary_rank_of_card _ (primeCode_galois_sq p hcop B hodd)
  rw [IsGalois.card_aut_eq_finrank]
  rw [primeCode_characterField_eq_gaussProductField p hcop B hodd]
  exact degree_gaussProductField p hcop B hodd

end Feit.ConductorWidth.Monomial
