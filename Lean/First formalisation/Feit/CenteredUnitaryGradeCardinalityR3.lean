import Feit.QuadraticSkewDimensionR2
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Nat.Sqrt

/-! Cardinality and square-root formulas for the actual rational centered grades.
Every dimension comparison and parity fact comes from the concrete matrix and
quadratic-descent proofs. No group quotient, radical, or character is supplied
by this module; those constructions remain separate dependencies. -/

noncomputable section
namespace Feit.CenteredUnitaryGradeCardinalityR3
open MatrixWeightTracePairingR2 CenteredUnitaryTraceFormR2

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

/-- The rational homogeneous grade is a genuine finite F-vector space. -/
theorem rationalGrade_finite (a : ℤ) : Finite (rationalGrade F K hquad lengths a) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

/-- Count actual rational vectors using the derived geometric dimension. -/
theorem rationalGrade_card (a : ℤ) :
    Nat.card (rationalGrade F K hquad lengths a) =
      Nat.card F ^ Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) a) := by
  let : Finite (rationalGrade F K hquad lengths a) := rationalGrade_finite F K hquad lengths a
  rw [Module.natCard_eq_pow_finrank (K := F),
    QuadraticSkewDimensionR2.centered_unitary_finrank F K hquad lengths a]

/-- The actual number of rational degree-one vectors is the exact displayed square. -/
theorem firstGrade_card_square :
    Nat.card (rationalGrade F K hquad lengths 1) =
      (Nat.card F ^
        (Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) 1) / 2)) ^ 2 := by
  rw [rationalGrade_card, ← pow_mul, Nat.mul_comm (_ / 2) 2,
    Nat.two_mul_div_two_of_even (CenteredGradeDimensionR2.centered_even_finrank K lengths)]

/-- The natural square root is calculated from actual cardinality, including the empty grade. -/
theorem firstGrade_sqrt_card :
    Nat.sqrt (Nat.card (rationalGrade F K hquad lengths 1)) =
      Nat.card F ^
        (Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) 1) / 2) := by
  rw [firstGrade_card_square, Nat.sqrt_eq']

/-- An actual degree-square equality with this grade determines the degree.
This elementary consequence does not assert that a group quotient has this cardinality. -/
theorem eq_degree_of_square_card (d : ℕ)
    (hd : d ^ 2 = Nat.card (rationalGrade F K hquad lengths 1)) :
    d = Nat.card F ^
      (Module.finrank K (grade K (CenteredJordanSumR2.weights lengths) 1) / 2) := by
  apply (pow_left_inj₀ (Nat.zero_le d) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
  exact hd.trans (firstGrade_card_square F K hquad lengths)

end Feit.CenteredUnitaryGradeCardinalityR3
