import Feit.ConductorWidthMultiplicityBalance

/-! The central multiplicity second moment singles out exactly one
degree-q(q-1) summand. This is an arithmetic deduction; its actual
representation-theoretic moment hypotheses must be proved separately. -/
noncomputable section
open scoped BigOperators
namespace Feit.ConductorWidth

theorem unique_weil_small_multiplicity {I : Type*} [Fintype I]
    (x : I → ℤ) (q : ℤ) (hq : 0 ≤ q)
    (hc : (Fintype.card I : ℤ) = q + 1)
    (hs : ∑ i, x i = q ^ 3)
    (hsq : (q + 1) * (∑ i, (x i) ^ 2) = q ^ 6 + q) :
    ∃ i : I, x i = q * (q - 1) ∧
      ∀ j : I, j ≠ i → x j = q * (q - 1) + 1 := by
  apply unique_small_multiplicity x (q * (q - 1))
  · rw [hc, hs]
    ring
  · rw [hc]
    apply mul_left_cancel₀ (show q + 1 ≠ 0 by omega)
    rw [hsq]
    ring

end Feit.ConductorWidth
