import Feit.ConductorWidthCodeSharp
import Mathlib.Data.Nat.Squarefree

/-! # Exact prime count and binary parameters for sharpness -/

noncomputable section
namespace Feit.ConductorWidth
open scoped BigOperators

theorem exists_sharp_binary_code (t : ℕ) (ht : 0 < t) :
    ∃ B : Submodule Code.F₂ (Fin t → Code.F₂), Code.FullSupport B ∧
      Code.coveringDimension B = Nat.log2 (t + 1) ∧
      Module.finrank Code.F₂ B = Nat.log2 (t + 1) := by
  have hk : 1 ≤ Nat.log2 (t + 1) := (Nat.le_log2 (by omega)).mpr (by norm_num; omega)
  have hpow : 2 ^ Nat.log2 (t + 1) - 1 ≤ t := by
    have := Nat.log2_self_le (show t + 1 ≠ 0 by omega)
    omega
  exact Code.exists_fullSupport_code_width_finrank _ _ (by omega) hpow

theorem prime_product_squarefree {t : ℕ} (p : Fin t → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) : Squarefree (∏ i, p i) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hp i) (hp j)).mpr (fun he => hij (hinj he)))
  · intro i _
    exact (hp i).squarefree

theorem prime_product_card {t : ℕ} (p : Fin t → ℕ)
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    (∏ i, p i).primeFactors.card = t := by
  classical
  have he : (∏ r ∈ Finset.univ.image p, r) = ∏ i, p i :=
    Finset.prod_image (fun _ _ _ _ h => hinj h)
  rw [← he, Nat.primeFactors_prod (by
    intro r hr
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
    exact hp i), Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem prime_product_odd {t : ℕ} (p : Fin t → ℕ) (hodd : ∀ i, Odd (p i)) :
    Odd (∏ i, p i) := by
  classical
  have hall (s : Finset (Fin t)) : Odd (∏ i ∈ s, p i) := by
    induction s using Finset.induction_on with
    | empty => simpa using (show Odd (1 : ℕ) from odd_one)
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        exact (hodd i).mul ih
  exact hall Finset.univ

end Feit.ConductorWidth
