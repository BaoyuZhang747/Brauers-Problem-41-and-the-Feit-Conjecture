import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Prime divisibility of actual invariant multiplicity sums

Replace each point of weight n by n literal labelled copies. A free p-group
action remains free on these copies, so a nontrivial p-group forces the total
weight to be divisible by p. No prescribed orbit partition or cardinal formula
is assumed. Weights may therefore be actual composition multiplicities.
-/

noncomputable section
namespace Feit.PrimeFreeMultiplicity

open scoped BigOperators

variable {P X : Type*} [Group P] [MulAction P X] [Fintype X]

/-- In a finite free action of a nontrivial p-group, every invariant natural
multiplicity sum is divisible by p. -/
theorem prime_dvd_sum (p : ℕ) [Fact p.Prime] [Nontrivial P]
    (hP : IsPGroup p P) (w : X → ℕ)
    (hfree : ∀ (g : P) (x : X), g • x = x → g = 1)
    (hinv : ∀ (g : P) (x : X), w (g • x) = w x) : p ∣ ∑ x, w x := by
  classical
  let W := {z : X × ℕ // z.2 < w z.1}
  let e : W ≃ (Σ x : X, Fin (w x)) :=
    { toFun := fun z => ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
      invFun := fun z => ⟨(z.1, z.2.val), z.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype W := Fintype.ofEquiv (Σ x : X, Fin (w x)) e.symm
  let : MulAction P W :=
    { smul g z := ⟨(g • z.val.1, z.val.2), by simpa only [hinv] using z.property⟩
      one_smul z := Subtype.ext (Prod.ext (one_smul P z.val.1) rfl)
      mul_smul g h z := Subtype.ext (Prod.ext (mul_smul g h z.val.1) rfl) }
  have hcard : Nat.card W = ∑ x, w x := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  by_contra hn
  have hnW : ¬ p ∣ Nat.card W := by rwa [hcard]
  obtain ⟨z, hz⟩ := hP.nonempty_fixed_point_of_prime_not_dvd_card W hnW
  obtain ⟨g, hg⟩ := exists_ne (1 : P)
  exact hg (hfree g z.val.1 (congrArg (fun y : W => y.val.1) (hz g)))

/-- A prime-order translation subgroup is the special case needed by the
two-prime detector. -/
theorem prime_dvd_sum_of_prime_card (p : ℕ) [Fact p.Prime] [Finite P]
    (hcard : Nat.card P = p) (w : X → ℕ)
    (hfree : ∀ (g : P) (x : X), g • x = x → g = 1)
    (hinv : ∀ (g : P) (x : X), w (g • x) = w x) : p ∣ ∑ x, w x := by
  have hp : p.Prime := Fact.out
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  apply prime_dvd_sum p (IsPGroup.of_card (n := 1) ?_) w hfree hinv
  simpa only [pow_one] using hcard

end Feit.PrimeFreeMultiplicity
