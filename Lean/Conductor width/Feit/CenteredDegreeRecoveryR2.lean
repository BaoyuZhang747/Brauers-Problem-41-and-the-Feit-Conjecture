import Feit.CenteredGradeDimensionR2
import Feit.WeightedUnipotentLeadingQuotientR2

/-! Exact recovery of the Heisenberg degree from its proved square.
The centered endpoint derives both the grade-one parity and the actual
leading-quotient index. It constructs no character and introduces no
Heisenberg, quotient-cardinality, or parity premise as a source input. -/

noncomputable section
namespace Feit.CenteredDegreeRecoveryR2
open MatrixWeightTracePairingR2 WeightedUnipotentSubgroupsR2

/-- Natural-number square recovery, with the parity assumption explicit only
in this elementary auxiliary lemma. -/
theorem eq_pow_half_of_square (d q m : ℕ) (hm : Even m) (h : d ^ 2 = q ^ m) :
    d = q ^ (m / 2) := by
  apply (pow_left_inj₀ (Nat.zero_le d) (Nat.zero_le (q ^ (m / 2))) (by decide : 2 ≠ 0)).mp
  rw [← pow_mul, Nat.mul_comm (m / 2) 2, Nat.two_mul_div_two_of_even hm]
  exact h

variable (K : Type*) [Field K] {S : Type*} [Fintype S]
  (lengths : S → ℕ)

/-- Actual centered coordinates supply the even exponent, in every characteristic. -/
theorem centered_degree_of_square (d : ℕ)
    (h : d ^ 2 = Nat.card K ^
      Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) 1)) :
    d = Nat.card K ^ (Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) 1) / 2) :=
  eq_pow_half_of_square d (Nat.card K) _
    (CenteredGradeDimensionR2.centered_even_finrank K lengths) h

/-- Recover the degree using the actual U1/U2 leading quotient. No index,
cardinality, or parity formula is supplied as an extra premise. -/
theorem centered_degree_of_square_index [Finite K] [DecidableEq S] (d : ℕ)
    (h : d ^ 2 = (nextSubgroup K (CenteredJordanSumR2.weights lengths) 1 (by decide)).index) :
    d = Nat.card K ^ (Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) 1) / 2) := by
  apply centered_degree_of_square K lengths d
  rw [h, leading_index_eq]

end Feit.CenteredDegreeRecoveryR2
