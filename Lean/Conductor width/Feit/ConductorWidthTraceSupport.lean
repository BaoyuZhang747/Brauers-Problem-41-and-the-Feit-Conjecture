import Feit.ConductorWidthCode
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Products of the primes in a binary word's support -/

noncomputable section
namespace Feit.ConductorWidth.Code

variable {I : Type*} [Fintype I]

def supportProduct (p : I → ℕ) (b : I → F₂) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i => b i ≠ 0), p i

theorem supportProduct_pos (p : I → ℕ) (hp : ∀ i, (p i).Prime) (b : I → F₂) :
    0 < supportProduct p b :=
  Finset.prod_pos fun i _ => (hp i).pos

theorem supportProduct_dvd_total (p : I → ℕ) (b : I → F₂) :
    supportProduct p b ∣ ∏ i, p i :=
  Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

theorem prime_dvd_supportProduct_iff (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) (b : I → F₂) (i : I) :
    p i ∣ supportProduct p b ↔ b i ≠ 0 := by
  classical
  rw [supportProduct, (hp i).prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨j, hj, hd⟩
    have hij : i = j := hinj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp hd)
    subst j
    exact (Finset.mem_filter.mp hj).2
  · intro h
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩, dvd_rfl⟩

theorem total_dvd_of_each_prime (p : I → ℕ) (hp : ∀ i, (p i).Prime)
    (hinj : Function.Injective p) {c : ℕ} (hc : ∀ i, p i ∣ c) :
    (∏ i, p i) ∣ c := by
  apply Fintype.prod_dvd_of_isRelPrime ?_ hc
  intro i j hij
  apply Nat.coprime_iff_isRelPrime.mp
  exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun heq => hij (hinj heq))

end Feit.ConductorWidth.Code
