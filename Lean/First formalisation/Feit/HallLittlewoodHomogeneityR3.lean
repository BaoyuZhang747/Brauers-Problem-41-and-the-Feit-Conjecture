import Feit.HallLittlewoodPolynomialNumeratorR3
import Feit.HomogeneousPolynomialDivisionR3

/-! The already constructed integral unnormalized Hall--Littlewood polynomial
has exactly the source homogeneous degree. This is derived by actual homogeneous
factor cancellation, not included in a polynomial-lift premise. -/
noncomputable section
open scoped BigOperators
namespace Feit.HallLittlewoodHomogeneityR3
open MvPolynomial HallLittlewoodFractionR3 HallLittlewoodPolynomialNumeratorR3
open PolynomialAntisymmetrizationR3 HomogeneousPolynomialDivisionR3
variable {n : ℕ}

theorem polynomialVandermonde_homogeneous :
    (polynomialVandermonde n).IsHomogeneous (pairs n).card := by
  have hh : ∀ ij : Fin n × Fin n, (X ij.1 - X ij.2 : Polynomials n).IsHomogeneous 1 :=
    fun ij => (homogeneousSubmodule (Fin n) Coeff 1).sub_mem
      (isHomogeneous_X Coeff ij.1) (isHomogeneous_X Coeff ij.2)
  simpa [polynomialVandermonde] using IsHomogeneous.prod (pairs n)
    (fun ij => (X ij.1 - X ij.2 : Polynomials n)) (fun _ => 1) (fun ij _ => hh ij)

theorem seedNumerator_homogeneous (μ : Fin n → ℕ) :
    (seedNumerator μ).IsHomogeneous ((∑ i, μ i) + (pairs n).card) := by
  have hm : (∏ i, (X i : Polynomials n) ^ μ i).IsHomogeneous (∑ i, μ i) :=
    IsHomogeneous.prod _ _ _ (fun i _ => isHomogeneous_X_pow i (μ i))
  have hf : (∏ ij ∈ pairs n, (X ij.1 - C Polynomial.X * X ij.2 : Polynomials n)).IsHomogeneous
      (pairs n).card := by
    have hh : ∀ ij : Fin n × Fin n,
        (X ij.1 - C Polynomial.X * X ij.2 : Polynomials n).IsHomogeneous 1 :=
      fun ij => (homogeneousSubmodule (Fin n) Coeff 1).sub_mem
        (isHomogeneous_X Coeff ij.1) (isHomogeneous_C_mul_X Polynomial.X ij.2)
    simpa using IsHomogeneous.prod (pairs n)
      (fun ij => (X ij.1 - C Polynomial.X * X ij.2 : Polynomials n))
      (fun _ => 1) (fun ij _ => hh ij)
  exact hm.mul hf

theorem alternatingNumerator_homogeneous (μ : Fin n → ℕ) :
    (alternatingNumerator μ).IsHomogeneous ((∑ i, μ i) + (pairs n).card) := by
  apply IsHomogeneous.sum
  intro e _
  simpa only [map_intCast] using ((seedNumerator_homogeneous μ).rename_isHomogeneous (f:=e)).C_mul
    (((Equiv.Perm.sign e : ℤ) : Coeff))

theorem numeratorPolynomial_homogeneous (μ : Fin n → ℕ) :
    (numeratorPolynomial μ).IsHomogeneous (∑ i, μ i) := by
  apply homogeneous_of_mul polynomialVandermonde_homogeneous
  · intro hz
    have he := map_polynomialVandermonde (n:=n)
    rw [hz, map_zero] at he
    exact vandermonde_ne_zero n he.symm
  · rw [← alternatingNumerator_eq]
    simpa only [Nat.add_comm] using alternatingNumerator_homogeneous μ

end Feit.HallLittlewoodHomogeneityR3
