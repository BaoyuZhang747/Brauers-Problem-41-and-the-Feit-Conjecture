import Feit.HallLittlewoodParameterNonzeroR3

/-! Specialization of the actual integral Hall--Littlewood lift agrees with
the literal rational symmetrization at the same parameter. The map used here
is from the polynomial ring only; no map out of its whole fraction field is
postulated. Nonvanishing of the specialized normalization is proved at the
source GL/GU parameters, with the original general divisibility input explicit.
-/

noncomputable section
open scoped BigOperators
namespace Feit.HallLittlewoodFractionSpecializationR3
open MvPolynomial HallLittlewoodFractionR3 HallLittlewoodPolynomialNumeratorR3
open HallLittlewoodIntegralBasisInputR3 HallLittlewoodParameterNonzeroR3
open SpecializedHallLittlewoodBasisR3 PolynomialAntisymmetrizationR3

abbrev RationalPolynomials (n : ℕ) := MvPolynomial (Fin n) ℚ
abbrev RationalFunctions (n : ℕ) := FractionRing (RationalPolynomials n)

def scalar (n : ℕ) : ℚ →+* RationalFunctions n :=
  (algebraMap (RationalPolynomials n) (RationalFunctions n)).comp MvPolynomial.C

def rationalCoordinate {n : ℕ} (i : Fin n) : RationalFunctions n :=
  algebraMap (RationalPolynomials n) (RationalFunctions n) (MvPolynomial.X i)

/-- Coefficientwise parameter evaluation, followed by the injective map of
the resulting rational polynomial ring into its own fraction field. -/
def specialization (n : ℕ) (t : ℚ) : Polynomials n →+* RationalFunctions n :=
  (algebraMap (RationalPolynomials n) (RationalFunctions n)).comp
    (MvPolynomial.map (parameterEvaluation t))

@[simp] theorem specialization_C (n : ℕ) (t : ℚ) (c : Coeff) :
    specialization n t (C c) = scalar n (parameterEvaluation t c) := by
  change (algebraMap (RationalPolynomials n) (RationalFunctions n))
    (MvPolynomial.map (parameterEvaluation t) (C c)) =
      (algebraMap (RationalPolynomials n) (RationalFunctions n)) (C (parameterEvaluation t c))
  rw [MvPolynomial.map_C]

@[simp] theorem specialization_X {n : ℕ} (t : ℚ) (i : Fin n) :
    specialization n t (X i) = rationalCoordinate i := by
  simp [specialization, rationalCoordinate]

theorem scalar_injective (n : ℕ) : Function.Injective (scalar n) :=
  (IsFractionRing.injective (RationalPolynomials n) (RationalFunctions n)).comp
    (MvPolynomial.C_injective (Fin n) ℚ)

theorem rationalCoordinate_sub_ne_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    rationalCoordinate i - rationalCoordinate j ≠ 0 := by
  intro h
  have he := (IsFractionRing.injective (RationalPolynomials n) (RationalFunctions n))
    (sub_eq_zero.mp h)
  exact hij (MvPolynomial.X_injective he)

def rationalVandermonde (n : ℕ) : RationalFunctions n :=
  ∏ ij ∈ pairs n, (rationalCoordinate ij.1 - rationalCoordinate ij.2)

theorem rationalVandermonde_ne_zero (n : ℕ) : rationalVandermonde n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ij hij
  exact rationalCoordinate_sub_ne_zero ij.1 ij.2 (ne_of_lt (Finset.mem_filter.mp hij).2)

@[simp] theorem specialization_vandermonde (n : ℕ) (t : ℚ) :
    specialization n t (polynomialVandermonde n) = rationalVandermonde n := by
  simp only [polynomialVandermonde, rationalVandermonde, map_prod, map_sub, specialization_X]

theorem rename_polynomialVandermonde {n : ℕ} (e : Equiv.Perm (Fin n)) :
    rename e (polynomialVandermonde n) =
      ((Equiv.Perm.sign e : ℤ) : Polynomials n) * polynomialVandermonde n := by
  apply IsFractionRing.injective (Polynomials n) (Functions n)
  rw [← permutation_algebraMap, map_polynomialVandermonde,
    permutation_vandermonde, map_mul, map_intCast, map_polynomialVandermonde]

def seedAt {n : ℕ} (t : ℚ) (μ : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    RationalFunctions n :=
  (∏ i, rationalCoordinate (e i) ^ μ i) *
    (∏ ij ∈ pairs n, (rationalCoordinate (e ij.1) - scalar n t * rationalCoordinate (e ij.2))) /
    (∏ ij ∈ pairs n, (rationalCoordinate (e ij.1) - rationalCoordinate (e ij.2)))

def symmetrizationAt {n : ℕ} (t : ℚ) (μ : Fin n → ℕ) : RationalFunctions n :=
  ∑ e : Equiv.Perm (Fin n), seedAt t μ e

def hallLittlewoodAt {n : ℕ} (t : ℚ) (μ : Fin n → ℕ) : RationalFunctions n :=
  symmetrizationAt t μ / scalar n (parameterEvaluation t (normalization μ))

theorem seedAt_eq {n : ℕ} (t : ℚ) (μ : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    seedAt t μ e = specialization n t (rename e (seedNumerator μ)) /
      specialization n t (rename e (polynomialVandermonde n)) := by
  simp only [seedAt, seedNumerator, polynomialVandermonde, map_prod,
    map_mul, map_sub, map_pow, rename_X, rename_C,
    specialization_X, specialization_C]
  have ht : parameterEvaluation t Polynomial.X = t := by simp [parameterEvaluation]
  rw [ht]

theorem symmetrizationAt_eq {n : ℕ} (t : ℚ) (μ : Fin n → ℕ) :
    symmetrizationAt t μ = specialization n t (numeratorPolynomial μ) := by
  have hv := rationalVandermonde_ne_zero n
  calc
    symmetrizationAt t μ =
        (∑ e : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign e : ℤ) : RationalFunctions n) *
            specialization n t (rename e (seedNumerator μ))) / rationalVandermonde n := by
      rw [symmetrizationAt, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      rw [seedAt_eq, rename_polynomialVandermonde, map_mul, map_intCast,
        specialization_vandermonde]
      have hs : (((Equiv.Perm.sign e : ℤ) : RationalFunctions n)) ^ 2 = 1 := by
        norm_cast
        rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
      have hi : (((Equiv.Perm.sign e : ℤ) : RationalFunctions n))⁻¹ =
          ((Equiv.Perm.sign e : ℤ) : RationalFunctions n) := by
        apply inv_eq_of_mul_eq_one_left
        simpa only [pow_two] using hs
      simp only [div_eq_mul_inv, mul_inv_rev, hi]
      ring
    _ = specialization n t (alternatingNumerator μ) / rationalVandermonde n := by
      simp only [alternatingNumerator, antisymmetrization, map_sum, map_mul, map_intCast]
    _ = specialization n t (numeratorPolynomial μ) := by
      rw [alternatingNumerator_eq, map_mul, specialization_vandermonde]
      exact mul_div_cancel_left₀ _ hv

/-- Exact equality with the literal specialized rational formula, under
the necessary scalar nonvanishing condition only. -/
theorem specialization_polynomial (h : NormalizationDivisibilityInput)
    {n d : ℕ} (t : ℚ) (μ : FiniteHomogeneousSymmetricR3.Shapes n d)
    (ht : parameterEvaluation t (normalization (FiniteHomogeneousSymmetricR3.rows μ)) ≠ 0) :
    specialization n t (HallLittlewoodIntegralBasisInputR3.polynomial h μ) =
      hallLittlewoodAt t (FiniteHomogeneousSymmetricR3.rows μ) := by
  have hz : scalar n (parameterEvaluation t
      (normalization (FiniteHomogeneousSymmetricR3.rows μ))) ≠ 0 :=
    (map_ne_zero_iff _ (scalar_injective n)).mpr ht
  rw [hallLittlewoodAt, symmetrizationAt_eq, eq_div_iff hz]
  have he := congrArg (specialization n t) (normalization_mul_polynomial h μ)
  rw [map_mul, specialization_C] at he
  exact (mul_comm _ _).trans he.symm

/-- Both GL and GU orbit parameters satisfy the denominator condition by
proved finite geometric-factor positivity. -/
theorem specialization_polynomial_orbit (h : NormalizationDivisibilityInput)
    {n k : ℕ} (Q : ℚ) (hQ : 1 < |Q|) (d : ℕ) (hd : 0 < d)
    (μ : FiniteHomogeneousSymmetricR3.Shapes n k) :
    specialization n (Q ^ d)⁻¹ (HallLittlewoodIntegralBasisInputR3.polynomial h μ) =
      hallLittlewoodAt (Q ^ d)⁻¹ (FiniteHomogeneousSymmetricR3.rows μ) :=
  specialization_polynomial h _ μ (eval_normalization_orbit_ne_zero Q hQ d hd _)

end Feit.HallLittlewoodFractionSpecializationR3
