import Feit.ConductorWidthTensorEigen

/-! # The spectral witness in the finite tensor construction

Cauchy's theorem supplies actual elements; faithful prime-order actions
supply primitive eigenvalues; the actual external tensor supplies the
nonzero common eigenvector. Rationality is proved on every power.
-/

noncomputable section
namespace Feit.ConductorWidth

open scoped BigOperators Function
open ConjectureE

universe u

variable (n : ℕ) (G : Fin n → Type u) [∀ i, Group (G i)] [∀ i, Finite (G i)]
  (χ : ∀ i, OrdinaryIrreducibleCharacter (G i))

theorem finExternalTensor_rational (hχ : ∀ i g, ∃ r : ℚ, (χ i).character g = (r : ℂ))
    (g : ∀ i, G i) : ∃ r : ℚ, (finExternalTensor n G χ).character g = (r : ℂ) := by
  choose r hr using fun i => hχ i (g i)
  refine ⟨∏ i, r i, ?_⟩
  rw [finExternalTensor_character]
  simp only [hr, Rat.cast_prod]

theorem finExternalTensor_spectral_at (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hcop : Pairwise (Nat.Coprime on p))
    (hfaith : ∀ i, Function.Injective (χ i).representation)
    (g : ∀ i, G i) (hg : ∀ i, orderOf (g i) = p i) :
    orderOf g = ∏ i, p i ∧
      ∃ z : ℂ, IsPrimitiveRoot z (∏ i, p i) ∧
        HasScalar (finExternalTensor n G χ).representation g z := by
  choose z hz hs using fun i => primitive_eigenvalue_of_prime_order
    (χ i).representation (hfaith i) (hp i) (g i) (hg i)
  refine ⟨orderOf_finProduct_coprime n G g p hg hcop, ∏ i, z i, ?_,
    finExternalTensor_hasScalar n G χ g z hs⟩
  apply IsPrimitiveRoot.iff_orderOf.mpr
  exact orderOf_product_coprime n z p (fun i => (hz i).eq_orderOf.symm) hcop

/-- The final spectral assertion for the actual finite tensor, conditional
only on its factor-group and factor-character hypotheses. In particular,
the eigenline and the element orders are conclusions, not supplied data. -/
theorem finExternalTensor_prime_spectral (p : Fin n → ℕ) (hp : ∀ i, (p i).Prime)
    (hcop : Pairwise (Nat.Coprime on p))
    (hdiv : ∀ i, p i ∣ Nat.card (G i))
    (hfaith : ∀ i, Function.Injective (χ i).representation)
    (hrat : ∀ i g, ∃ r : ℚ, (χ i).character g = (r : ℂ)) :
    ∃ g : ∀ i, G i, ∃ z : ℂ,
      orderOf g = ∏ i, p i ∧ orderOf z = ∏ i, p i ∧
      HasScalar (finExternalTensor n G χ).representation g z ∧
      ∀ k : ℕ, ∃ r : ℚ, (finExternalTensor n G χ).character (g ^ k) = (r : ℂ) := by
  have hchoose : ∀ i, ∃ g : G i, orderOf g = p i := by
    intro i
    letI : Fact (p i).Prime := ⟨hp i⟩
    exact exists_prime_orderOf_dvd_card' (p i) (hdiv i)
  choose g hg using hchoose
  obtain ⟨hord, z, hz, hs⟩ := finExternalTensor_spectral_at n G χ p hp hcop hfaith g hg
  exact ⟨g, z, hord, hz.eq_orderOf.symm, hs,
    fun k => finExternalTensor_rational n G χ hrat (g ^ k)⟩

end Feit.ConductorWidth
