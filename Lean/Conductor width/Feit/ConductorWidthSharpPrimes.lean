import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! # Arbitrarily many distinct primes in the admissible progression

This uses the cached, proved Mathlib Dirichlet theorem. No infinitude or
prime-existence statement is an input to the conductor-width construction.
-/

noncomputable section
namespace Feit.ConductorWidth

theorem exists_distinct_primes_seven_mod_twelve (t : ℕ) :
    ∃ p : Fin t → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧ p i % 12 = 7 := by
  have h : Set.Infinite {p : ℕ | p.Prime ∧ p ≡ 7 [MOD 12]} :=
    Nat.infinite_setOfPred_prime_and_modEq (by decide) (by decide)
  let e := Set.Infinite.natEmbedding {p : ℕ | p.Prime ∧ p ≡ 7 [MOD 12]} h
  refine ⟨fun i => (e i.val).val, ?_, ?_⟩
  · intro i j hij
    exact Fin.ext (e.injective (Subtype.ext hij))
  · intro i
    exact ⟨(e i.val).property.1, (e i.val).property.2⟩

end Feit.ConductorWidth
