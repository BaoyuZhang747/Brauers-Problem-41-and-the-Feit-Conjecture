import Feit.PolynomialAntisymmetrizationR3
import Mathlib.LinearAlgebra.Vandermonde

/-! The unnormalized Hall--Littlewood symmetrization is an actual integral
polynomial. This proves precisely Macdonald III.1 (1.1), p.204, by cancellation
of the Vandermonde using an actual alternating numerator. The further division
by the multiplicity normalization v_mu(t) is deliberately separate. -/
noncomputable section
open scoped BigOperators
namespace Feit.HallLittlewoodPolynomialNumeratorR3
open MvPolynomial HallLittlewoodFractionR3 PolynomialAntisymmetrizationR3

variable {n : ℕ}

def polynomialVandermonde (n : ℕ) : Polynomials n :=
  ∏ ij ∈ pairs n, (X ij.1 - X ij.2)

def seedNumerator (μ : Fin n → ℕ) : Polynomials n :=
  (∏ i, X i ^ μ i) * (∏ ij ∈ pairs n, (X ij.1 - C Polynomial.X * X ij.2))

def alternatingNumerator (μ : Fin n → ℕ) : Polynomials n :=
  antisymmetrization (seedNumerator μ)

theorem polynomialVandermonde_dvd (μ : Fin n → ℕ) :
    polynomialVandermonde n ∣ alternatingNumerator μ :=
  vandermonde_dvd_antisymmetrization (seedNumerator μ)

/-- An actual polynomial quotient, constructed by proved divisibility. -/
def numeratorPolynomial (μ : Fin n → ℕ) : Polynomials n :=
  Classical.choose (polynomialVandermonde_dvd μ)

theorem alternatingNumerator_eq (μ : Fin n → ℕ) :
    alternatingNumerator μ = polynomialVandermonde n * numeratorPolynomial μ :=
  Classical.choose_spec (polynomialVandermonde_dvd μ)

theorem pairs_product_eq_det {R : Type*} [CommRing R] (v : Fin n → R) :
    (∏ ij ∈ pairs n, (v ij.1 - v ij.2)) = Matrix.det (Matrix.vandermonde (fun i => -v i)) := by
  rw [Matrix.det_vandermonde]
  simp only [neg_sub_neg]
  rw [pairs, Finset.prod_filter, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

theorem permutation_vandermonde (e : Equiv.Perm (Fin n)) :
    permutation n e (vandermonde n) =
      ((Equiv.Perm.sign e : ℤ) : Functions n) * vandermonde n := by
  change permutation n e (∏ ij ∈ pairs n, (coordinate ij.1 - coordinate ij.2)) = _
  simp only [map_prod, map_sub, permutation_variable]
  rw [pairs_product_eq_det (fun i => coordinate (e i)), vandermonde, pairs_product_eq_det coordinate]
  have he : Matrix.vandermonde (fun i => -coordinate (e i)) =
      (Matrix.vandermonde (fun i => -coordinate i)).submatrix e id := by
    rfl
  rw [he, Matrix.det_permute]

@[simp] theorem map_polynomialVandermonde :
    algebraMap (Polynomials n) (Functions n) (polynomialVandermonde n) = vandermonde n := by
  simp [polynomialVandermonde, vandermonde, coordinate, map_prod]

@[simp] theorem map_seedNumerator (μ : Fin n → ℕ) :
    algebraMap (Polynomials n) (Functions n) (seedNumerator μ) =
      (∏ i, coordinate i ^ μ i) *
        (∏ ij ∈ pairs n, (coordinate ij.1 - parameter n * coordinate ij.2)) := by
  simp [seedNumerator, coordinate, parameter, coefficient, map_prod]

theorem map_alternatingNumerator (μ : Fin n → ℕ) :
    algebraMap (Polynomials n) (Functions n) (alternatingNumerator μ) =
      vandermonde n * symmetrization μ := by
  rw [alternatingNumerator, antisymmetrization, map_sum, symmetrization, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [map_mul, map_intCast, ← permutation_algebraMap, map_seedNumerator]
  change ((Equiv.Perm.sign e : ℤ) : Functions n) *
      permutation n e _ = vandermonde n * permutation n e (seed μ)
  rw [seed, map_div₀, permutation_vandermonde]
  have hs : (((Equiv.Perm.sign e : ℤ) : Functions n)) ^ 2 = 1 := by
    norm_cast
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]
  have hv := vandermonde_ne_zero n
  have hs0 : ((Equiv.Perm.sign e : ℤ) : Functions n) ≠ 0 := by
    intro hz
    simp [hz] at hs
  field_simp
  ring_nf
  rw [hs]
  simp
  left
  apply Finset.prod_congr rfl
  intro ij _
  ring

theorem map_numeratorPolynomial (μ : Fin n → ℕ) :
    algebraMap (Polynomials n) (Functions n) (numeratorPolynomial μ) = symmetrization μ := by
  have he := congrArg (algebraMap (Polynomials n) (Functions n)) (alternatingNumerator_eq μ)
  rw [map_alternatingNumerator, map_mul, map_polynomialVandermonde] at he
  exact mul_left_cancel₀ (vandermonde_ne_zero n) he.symm

/-- The literal rational formula lies in the integral polynomial subring. -/
theorem symmetrization_is_polynomial (μ : Fin n → ℕ) :
    ∃ p : Polynomials n, algebraMap (Polynomials n) (Functions n) p = symmetrization μ :=
  ⟨numeratorPolynomial μ, map_numeratorPolynomial μ⟩

theorem numeratorPolynomial_symmetric (μ : Fin n → ℕ) (e : Equiv.Perm (Fin n)) :
    rename e (numeratorPolynomial μ) = numeratorPolynomial μ := by
  apply IsFractionRing.injective (Polynomials n) (Functions n)
  rw [← permutation_algebraMap, map_numeratorPolynomial, permutation_symmetrization]

/-- Exact remaining normalization: only v_mu(t) is left in the denominator. -/
theorem hallLittlewood_eq_polynomial_div_normalization (μ : Fin n → ℕ) :
    hallLittlewood μ = algebraMap (Polynomials n) (Functions n) (numeratorPolynomial μ) /
      coefficient n (normalization μ) := by
  rw [map_numeratorPolynomial]
  rfl

end Feit.HallLittlewoodPolynomialNumeratorR3

