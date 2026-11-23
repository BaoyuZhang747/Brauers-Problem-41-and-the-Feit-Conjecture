import Feit.FiniteTensorDecomposition
import Feit.CentralCharacter

/-!
# The central scalar and kernel of an actual finite tensor product

The scalar character of the constructed finite external tensor representation
is the product of the actual scalar characters of its irreducible factors.
Combined with the proved decomposition theorem, this identifies the kernel
of a central covering map with the product scalar kernel when the character
downstairs has faithful central character. These are the representation and
kernel steps in the first part of `red:components`.
-/

noncomputable section

namespace Feit

universe u v

/-- Evaluation at one coordinate restricts to a homomorphism of centers. -/
def centerPiCoordinate {ι : Type v} (G : ι → Type u) [∀ i, Group (G i)]
    (i : ι) : Subgroup.center (∀ i, G i) →* Subgroup.center (G i) where
  toFun z := ⟨z.val i, by
    have hz : z.val ∈ Subgroup.pi Set.univ (fun i => Subgroup.center (G i)) := by
      simpa only [Subgroup.center_pi] using z.property
    exact hz i (Set.mem_univ i)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The actual product of the unit-valued central characters of the factors. -/
def productCentralCharacter {ι : Type v} [Fintype ι]
    (G : ι → Type u) [∀ i, Group (G i)]
    (ρ : ∀ i, OrdinaryIrreducibleCharacter (G i)) :
    Subgroup.center (∀ i, G i) →* ℂˣ where
  toFun z := ∏ i, (ρ i).centralCharacter (centerPiCoordinate G i z)
  map_one' := by simp
  map_mul' z w := by simp [Finset.prod_mul_distrib]

theorem productCentralCharacter_coe {ι : Type v} [Fintype ι]
    (G : ι → Type u) [∀ i, Group (G i)]
    (ρ : ∀ i, OrdinaryIrreducibleCharacter (G i))
    (z : Subgroup.center (∀ i, G i)) :
    (productCentralCharacter G ρ z : ℂ) =
      ∏ i, ((ρ i).centralCharacter (centerPiCoordinate G i z) : ℂ) := by
  simp [productCentralCharacter]

theorem finExternalTensor_degree (n : ℕ) (G : Fin n → Type u)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (ρ : ∀ i, OrdinaryIrreducibleCharacter (G i)) :
    (finExternalTensor n G ρ).degree = ∏ i, (ρ i).degree := by
  have h := finExternalTensor_character n G ρ 1
  simp only [OrdinaryIrreducibleCharacter.character_one, Pi.one_apply] at h
  exact_mod_cast h

/-- The scalar formula is proved from the actual tensor trace and degree,
so it is independent of the coordinate realizations used in the iteration. -/
theorem finExternalTensor_centralCharacter (n : ℕ) (G : Fin n → Type u)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (ρ : ∀ i, OrdinaryIrreducibleCharacter (G i)) :
    (finExternalTensor n G ρ).centralCharacter = productCentralCharacter G ρ := by
  ext z
  rw [OrdinaryIrreducibleCharacter.centralCharacter_coe_eq_character_div_degree,
    finExternalTensor_character, finExternalTensor_degree, productCentralCharacter_coe,
    Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact ((ρ i).centralCharacter_coe_eq_character_div_degree
    (centerPiCoordinate G i z)).symm

theorem finExternalTensor_representation_center (n : ℕ) (G : Fin n → Type u)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (ρ : ∀ i, OrdinaryIrreducibleCharacter (G i))
    (z : Subgroup.center (∀ i, G i)) :
    (finExternalTensor n G ρ).representation z =
      (productCentralCharacter G ρ z : ℂ) •
        (1 : Module.End ℂ (Fin (finExternalTensor n G ρ).dimension → ℂ)) := by
  rw [OrdinaryIrreducibleCharacter.representation_center, finExternalTensor_centralCharacter]

/-- The product scalar kernel is exactly the tensor representation kernel
restricted to the actual center of the product group. -/
theorem productCentralCharacter_ker_map (n : ℕ) (G : Fin n → Type u)
    [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (ρ : ∀ i, OrdinaryIrreducibleCharacter (G i)) :
    (productCentralCharacter G ρ).ker.map (Subgroup.center (∀ i, G i)).subtype =
      (finExternalTensor n G ρ).representation.ker ⊓ Subgroup.center (∀ i, G i) := by
  rw [← finExternalTensor_centralCharacter]
  exact OrdinaryIrreducibleCharacter.centralCharacter_ker_map _

/-- A central covering kernel is the product scalar kernel after an actual
tensor character identification. Faithfulness is required only on the center
of the character downstairs. -/
theorem productCentralCharacter_ker_eq_cover_kernel
    (n : ℕ) (G : Fin n → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    {N : Type v} [Group N] (π : (∀ i, G i) →* N) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center (∀ i, G i))
    (θ : OrdinaryIrreducibleCharacter N) (hθ : Function.Injective θ.centralCharacter)
    (ρ : ∀ i, OrdinaryIrreducibleCharacter (G i))
    (hchar : (θ.pullback π hπ).character = (finExternalTensor n G ρ).character) :
    (productCentralCharacter G ρ).ker.map (Subgroup.center (∀ i, G i)).subtype =
      π.ker := by
  rw [← finExternalTensor_centralCharacter,
    ← OrdinaryIrreducibleCharacter.centralCharacter_eq_of_character_eq hchar]
  exact θ.centralCharacter_pullback_ker_map_eq π hπ hθ hker

/-- The tensor factors and the scalar-kernel identification are both derived
from the inflated irreducible character, not supplied as decomposition data. -/
theorem exists_fin_tensor_factors_with_cover_kernel
    (n : ℕ) (G : Fin n → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    {N : Type v} [Group N] (π : (∀ i, G i) →* N) (hπ : Function.Surjective π)
    (hker : π.ker ≤ Subgroup.center (∀ i, G i))
    (θ : OrdinaryIrreducibleCharacter N) (hθ : Function.Injective θ.centralCharacter) :
    ∃ ρ : ∀ i, OrdinaryIrreducibleCharacter (G i),
      (θ.pullback π hπ).character = (finExternalTensor n G ρ).character ∧
      (productCentralCharacter G ρ).ker.map (Subgroup.center (∀ i, G i)).subtype = π.ker := by
  obtain ⟨ρ, hρ⟩ := exists_fin_external_character_factors n G (θ.pullback π hπ)
  have hchar : (θ.pullback π hπ).character = (finExternalTensor n G ρ).character := by
    rw [hρ]
    funext g
    exact (finExternalTensor_character n G ρ g).symm
  exact ⟨ρ, hchar, productCentralCharacter_ker_eq_cover_kernel n G π hπ hker θ hθ ρ hchar⟩

end Feit
