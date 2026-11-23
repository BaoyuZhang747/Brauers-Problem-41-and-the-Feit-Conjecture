import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Algebra.Rat

/-! Rational independence separates the actual integer multiplicity vectors
after nonzero rational scaling. No algebraicity of the independent numbers
or desired eigenvalue separation is assumed. -/
noncomputable section
namespace Feit.ConvolutionEigenvalueSeparationR11
open scoped BigOperators

variable {J V : Type*} [Fintype J] [AddCommGroup V] [Module ℚ V]

def weightedValue (c : J → V) (m : J → ℤ) (q : ℚ) : V :=
  q • ∑ j, (m j : ℚ) • c j

theorem weightedValue_ne_zero (c : J → V) (hc : LinearIndependent ℚ c)
    (m : J → ℤ) (hm : m ≠ 0) (q : ℚ) (hq : q ≠ 0) :
    weightedValue c m q ≠ 0 := by
  intro he
  change q • (∑ j, (m j : ℚ) • c j) = 0 at he
  simp only [Finset.smul_sum, smul_smul] at he
  apply hm
  funext j
  have hj := (Fintype.linearIndependent_iff.mp hc) _ he j
  have hz : (m j : ℚ) = 0 := (mul_eq_zero.mp hj).resolve_left hq
  exact Int.cast_eq_zero.mp hz

theorem proportional_of_weightedValue_eq (c : J → V) (hc : LinearIndependent ℚ c)
    (m n : J → ℤ) (q t : ℚ) (hq : q ≠ 0)
    (he : weightedValue c m q = weightedValue c n t) :
    ∀ j, (m j : ℚ) = (t / q) * (n j : ℚ) := by
  change q • (∑ j, (m j : ℚ) • c j) = t • (∑ j, (n j : ℚ) • c j) at he
  simp only [Finset.smul_sum, smul_smul] at he
  intro j
  have hj := hc.eq_coords_of_eq he j
  calc
    (m j : ℚ) = q⁻¹ * (q * (m j : ℚ)) := by simp [← mul_assoc, hq]
    _ = q⁻¹ * (t * (n j : ℚ)) := congrArg (fun a : ℚ => q⁻¹ * a) hj
    _ = (t / q) * (n j : ℚ) := by simp only [div_eq_mul_inv, mul_left_comm, mul_assoc]

/-- Nonzero vectors and pairwise failure of rational proportionality give
all the nonzero, distinct eigenvalues required by interpolation. -/
theorem separated {I : Type*} (c : J → V) (hc : LinearIndependent ℚ c)
    (m : I → J → ℤ) (hm : ∀ i, m i ≠ 0)
    (hprop : ∀ i k, i ≠ k → ¬ ∃ a : ℚ, ∀ j, (m i j : ℚ) = a * (m k j : ℚ))
    (N : ℚ) (hN : N ≠ 0) (d : I → ℚ) (hd : ∀ i, d i ≠ 0) :
    (∀ i, weightedValue c (m i) (N / d i) ≠ 0) ∧
      Function.Injective (fun i => weightedValue c (m i) (N / d i)) := by
  refine ⟨fun i => weightedValue_ne_zero c hc (m i) (hm i) _ (div_ne_zero hN (hd i)), ?_⟩
  intro i k he
  by_contra hik
  exact hprop i k hik ⟨(N / d k) / (N / d i),
    proportional_of_weightedValue_eq c hc (m i) (m k) _ _ (div_ne_zero hN (hd i)) he⟩

/-- The rational-module expression is the literal complex eigenvalue
normalization used for convolution of irreducible characters. -/
theorem weightedValue_complex (c : J → ℂ) (m : J → ℤ) (N d : ℚ) :
    weightedValue c m (N / d) =
      (N : ℂ) / (d : ℂ) * ∑ j, c j * (m j : ℂ) := by
  simp only [weightedValue, Rat.smul_def, Rat.cast_div, Rat.cast_intCast]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

end Feit.ConvolutionEigenvalueSeparationR11
