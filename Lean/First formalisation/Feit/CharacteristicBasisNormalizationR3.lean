import Feit.FiniteGreenAlphabetR3
import Mathlib.LinearAlgebra.Basis.SMul

/-! The actual rational normalization of the characteristic-map polynomial
basis. For a tuple of genuine diagrams the exponent is the weighted sum of the
already defined row statistic. Nonzero Q gives an actual unit, and the checked
`Basis.unitsSMul` construction produces the normalized basis with its inverse
coordinate factor. Q = -q is the unitary convention; the irreducible-character
global sign is separate. These are algebraic identities, with no literature
input, character comparison or freely assumed normalized basis.
-/
noncomputable section
open scoped BigOperators
namespace Feit.CharacteristicBasisNormalizationR3
open FiniteGreenAlphabetR3

variable {O : Type*} [Fintype O] (d : O → ℕ)

def weightedStatistic (μ : O → YoungDiagram) : ℕ :=
  ∑ o, d o * partitionStatistic (μ o)

def normalizingScalar (Q : ℚ) (μ : O → YoungDiagram) : ℚ :=
  Q ^ (-(weightedStatistic d μ : ℤ))

theorem normalizingScalar_eq_inv_pow (Q : ℚ) (μ : O → YoungDiagram) :
    normalizingScalar d Q μ = (Q ^ weightedStatistic d μ)⁻¹ := by
  simp [normalizingScalar]

theorem normalizingScalar_ne_zero (Q : ℚ) (hQ : Q ≠ 0) (μ : O → YoungDiagram) :
    normalizingScalar d Q μ ≠ 0 := zpow_ne_zero _ hQ

theorem normalizingScalar_inv (Q : ℚ) (μ : O → YoungDiagram) :
    (normalizingScalar d Q μ)⁻¹ = Q ^ weightedStatistic d μ := by
  rw [normalizingScalar_eq_inv_pow, inv_inv]

theorem normalizingScalar_product (Q : ℚ) (μ : O → YoungDiagram) :
    normalizingScalar d Q μ =
      ∏ o, ((Q ^ d o)⁻¹) ^ partitionStatistic (μ o) := by
  rw [normalizingScalar_eq_inv_pow]
  simp_rw [← inv_pow, ← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  rfl

omit [Fintype O] in
theorem inverseParameter_eq_zpow (Q : ℚ) (o : O) :
    (Q ^ d o)⁻¹ = Q ^ (-(d o : ℤ)) := by simp

omit [Fintype O] in
theorem inverseParameter_ne_zero (Q : ℚ) (hQ : Q ≠ 0) (o : O) :
    (Q ^ d o)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hQ)

theorem normalizingScalar_neg (q : ℚ) (μ : O → YoungDiagram) :
    normalizingScalar d (-q) μ =
      (-1 : ℚ) ^ weightedStatistic d μ * normalizingScalar d q μ := by
  simp only [normalizingScalar_eq_inv_pow]
  rw [neg_pow, mul_inv_rev]
  simp only [← inv_pow, inv_neg, inv_one]
  exact mul_comm _ _

def normalizingUnit (Q : ℚ) (hQ : Q ≠ 0) (μ : O → YoungDiagram) : ℚˣ :=
  Units.mk0 (normalizingScalar d Q μ) (normalizingScalar_ne_zero d Q hQ μ)

@[simp] theorem normalizingUnit_val (Q : ℚ) (hQ : Q ≠ 0) (μ : O → YoungDiagram) :
    (normalizingUnit d Q hQ μ : ℚ) = normalizingScalar d Q μ := rfl

variable {I M : Type*} [AddCommGroup M] [Module ℚ M]
variable (Q : ℚ) (hQ : Q ≠ 0) (labels : I → O → YoungDiagram)
variable (b : Module.Basis I ℚ M)

/-- Actual normalization of any given basis indexed by actual diagram tuples. -/
def normalizedBasis : Module.Basis I ℚ M :=
  b.unitsSMul (fun i => normalizingUnit d Q hQ (labels i))

theorem normalizedBasis_apply (i : I) :
    normalizedBasis d Q hQ labels b i = normalizingScalar d Q (labels i) • b i := by
  rw [normalizedBasis, Module.Basis.unitsSMul_apply]
  rfl

theorem normalizedBasis_repr (x : M) (i : I) :
    (normalizedBasis d Q hQ labels b).repr x i =
      Q ^ weightedStatistic d (labels i) * b.repr x i := by
  rw [normalizedBasis, Module.Basis.repr_unitsSMul]
  change (normalizingScalar d Q (labels i))⁻¹ * b.repr x i = _
  rw [normalizingScalar_inv]

include hQ in
theorem normalized_expansion [Fintype I] (x : M) :
    ∑ i, (Q ^ weightedStatistic d (labels i) * b.repr x i) •
      (normalizingScalar d Q (labels i) • b i) = x := by
  simpa only [normalizedBasis_repr, normalizedBasis_apply] using
    (normalizedBasis d Q hQ labels b).sum_repr x

theorem normalizedBasis_repr_neg (q : ℚ) (hq : q ≠ 0) (x : M) (i : I) :
    (normalizedBasis d (-q) (neg_ne_zero.mpr hq) labels b).repr x i =
      (-1 : ℚ) ^ weightedStatistic d (labels i) *
        q ^ weightedStatistic d (labels i) * b.repr x i := by
  rw [normalizedBasis_repr, neg_pow]

end Feit.CharacteristicBasisNormalizationR3
