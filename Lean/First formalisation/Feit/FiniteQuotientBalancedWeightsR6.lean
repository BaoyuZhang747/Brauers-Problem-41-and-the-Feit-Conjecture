import Feit.FiniteInvolutionSeparatingWeightsR6

/-! Balanced integral weights on a finite set separate exactly the fibres of
an actual finite quotient. Their sum is zero, and every permutation of the
quotient preserves the weight-fibre relation. This supplies the full orbit
centralizer used in the no-pure-graph branch, without a selected cocharacter
or geometric Levi premise. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteQuotientBalancedWeightsR6

variable (I Y : Type*) [Fintype I] [Fintype Y]

def weights (q : I → Y) (i : I) : ℤ :=
  (Fintype.card I : ℤ) * (FiniteInvolutionSeparatingWeightsR6.rank Y (q i) : ℤ) -
    ∑j : I, (FiniteInvolutionSeparatingWeightsR6.rank Y (q j) : ℤ)

theorem weights_sum (q : I → Y) : ∑i : I, weights I Y q i = 0 := by
  unfold weights
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem weights_eq_iff (q : I → Y) (i j : I) :
    weights I Y q i = weights I Y q j ↔ q i = q j := by
  constructor
  · intro h
    letI : Nonempty I := ⟨i⟩
    have hc : (Fintype.card I : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    unfold weights at h
    have hh := mul_left_cancel₀ hc (sub_left_inj.mp h)
    apply FiniteInvolutionSeparatingWeightsR6.rank_injective Y
    exact_mod_cast hh
  · intro h
    simp only [weights, h]

theorem fibers_permutation (q : I → Y) (tau : Equiv.Perm Y) (i j : I) :
    weights I Y (tau ∘ q) i = weights I Y (tau ∘ q) j ↔
      weights I Y q i = weights I Y q j := by
  rw [weights_eq_iff, weights_eq_iff]
  exact tau.injective.eq_iff

theorem fibers_equivariant (q : I → Y) (pi : Equiv.Perm I) (tau : Equiv.Perm Y)
    (hq : ∀i, q (pi i) = tau (q i)) (i j : I) :
    weights I Y q (pi i) = weights I Y q (pi j) ↔
      weights I Y q i = weights I Y q j := by
  rw [weights_eq_iff, weights_eq_iff, hq, hq]
  exact tau.injective.eq_iff

theorem weights_ne_of_distinct (q : I → Y) (i j : I) (hij : q i ≠ q j) :
    weights I Y q i ≠ weights I Y q j :=
  fun h => hij ((weights_eq_iff I Y q i j).mp h)

end Feit.FiniteQuotientBalancedWeightsR6
