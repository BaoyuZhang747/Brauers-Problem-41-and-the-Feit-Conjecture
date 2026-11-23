import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Perm

/-! The literal finite Hall--Littlewood symmetrization in a fraction field.

Macdonald (1995), second edition, III.1 (1.5), p.207, and III.2 (2.1),
p.208, use all permutations and the normalization product over multiplicities
of all parts, including the padded zero parts. Here both the parameter and
the variables are genuine indeterminates over the integers. The normalization
has constant term one and is nonzero; coordinate-difference denominators are
nonzero. The displayed fraction-field expression is constructed, and its
symmetry is proved. Polynomial divisibility, alphabet stability, and character
identification are not premises or conclusions of this module.
-/

noncomputable section
open scoped BigOperators
namespace Feit.HallLittlewoodFractionR3

abbrev Coeff := Polynomial ℤ
abbrev Polynomials (n : ℕ) := MvPolynomial (Fin n) Coeff
abbrev Functions (n : ℕ) := FractionRing (Polynomials n)

/-- The product [1]_t ... [m]_t, written as an actual integer polynomial. -/
def qFactorial (m : ℕ) : Coeff :=
  ∏ j ∈ Finset.range m, ∑ k ∈ Finset.range (j + 1), Polynomial.X ^ k

@[simp] theorem qFactorial_zero : qFactorial 0 = 1 := by simp [qFactorial]
@[simp] theorem qFactorial_one : qFactorial 1 = 1 := by simp [qFactorial]

theorem qFactorial_eval_zero (m : ℕ) : Polynomial.eval 0 (qFactorial m) = 1 := by
  change Polynomial.evalRingHom (0 : ℤ) (qFactorial m) = 1
  simp [qFactorial, map_prod, map_sum, zero_pow_eq]

variable {n : ℕ}

def multiplicity (μ : Fin n → ℕ) (a : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => μ i = a)).card

/-- Includes the actual zero multiplicity whenever the tuple contains zeros. -/
def normalization (μ : Fin n → ℕ) : Coeff :=
  ∏ a ∈ Finset.univ.image μ, qFactorial (multiplicity μ a)

theorem normalization_eval_zero (μ : Fin n → ℕ) :
    Polynomial.eval 0 (normalization μ) = 1 := by
  change Polynomial.evalRingHom (0 : ℤ) (normalization μ) = 1
  simp [normalization, map_prod, qFactorial_eval_zero]

theorem normalization_ne_zero (μ : Fin n → ℕ) : normalization μ ≠ 0 := by
  intro hz
  have := normalization_eval_zero μ
  rw [hz, Polynomial.eval_zero] at this
  exact zero_ne_one this

def coefficient (n : ℕ) : Coeff →+* Functions n :=
  (algebraMap (Polynomials n) (Functions n)).comp MvPolynomial.C

def coordinate (i : Fin n) : Functions n :=
  algebraMap (Polynomials n) (Functions n) (MvPolynomial.X i)

def parameter (n : ℕ) : Functions n := coefficient n Polynomial.X

theorem coefficient_injective (n : ℕ) : Function.Injective (coefficient n) :=
  (IsFractionRing.injective (Polynomials n) (Functions n)).comp
    (MvPolynomial.C_injective (Fin n) Coeff)

theorem coefficient_normalization_ne_zero (μ : Fin n → ℕ) :
    coefficient n (normalization μ) ≠ 0 := by
  exact (map_ne_zero_iff _ (coefficient_injective n)).mpr (normalization_ne_zero μ)

def polynomialPermutation (n : ℕ) : Equiv.Perm (Fin n) →* (Polynomials n ≃+* Polynomials n) where
  toFun e := (MvPolynomial.renameEquiv Coeff e).toRingEquiv
  map_one' := by
    apply RingEquiv.ext
    intro p
    exact MvPolynomial.rename_id_apply p
  map_mul' e f := by
    apply RingEquiv.ext
    intro p
    change MvPolynomial.rename (e * f) p =
      MvPolynomial.rename e (MvPolynomial.rename f p)
    rw [MvPolynomial.rename_rename]
    rfl

/-- The actual permutation action extended to the fraction field. -/
def permutation (n : ℕ) : Equiv.Perm (Fin n) →* (Functions n ≃+* Functions n) :=
  (IsFractionRing.ringEquivOfRingEquivHom (Polynomials n) (Functions n)).comp
    (polynomialPermutation n)

theorem permutation_algebraMap (e : Equiv.Perm (Fin n)) (p : Polynomials n) :
    permutation n e (algebraMap (Polynomials n) (Functions n) p) =
      algebraMap (Polynomials n) (Functions n) (MvPolynomial.rename e p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p

@[simp] theorem permutation_coefficient (e : Equiv.Perm (Fin n)) (c : Coeff) :
    permutation n e (coefficient n c) = coefficient n c := by
  change permutation n e (algebraMap (Polynomials n) (Functions n) (MvPolynomial.C c)) = _
  rw [permutation_algebraMap, MvPolynomial.rename_C]
  rfl

@[simp] theorem permutation_variable (e : Equiv.Perm (Fin n)) (i : Fin n) :
    permutation n e (coordinate i) = coordinate (e i) := by
  rw [coordinate, permutation_algebraMap, MvPolynomial.rename_X]
  rfl

@[simp] theorem permutation_parameter (e : Equiv.Perm (Fin n)) :
    permutation n e (parameter n) = parameter n := permutation_coefficient e _

theorem variable_sub_ne_zero (i j : Fin n) (hij : i ≠ j) :
    coordinate i - coordinate j ≠ 0 := by
  intro h
  have he := (IsFractionRing.injective (Polynomials n) (Functions n)) (sub_eq_zero.mp h)
  exact hij (MvPolynomial.X_injective he)

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

def vandermonde (n : ℕ) : Functions n :=
  ∏ ij ∈ pairs n, (coordinate ij.1 - coordinate ij.2)

theorem vandermonde_ne_zero (n : ℕ) : vandermonde n ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro ij hij
  exact variable_sub_ne_zero ij.1 ij.2 (ne_of_lt (Finset.mem_filter.mp hij).2)

/-- The unsymmetrized rational expression x^mu product_(i<j)(x_i-t*x_j)/(x_i-x_j). -/
def seed (μ : Fin n → ℕ) : Functions n :=
  (∏ i, coordinate i ^ μ i) *
    (∏ ij ∈ pairs n, (coordinate ij.1 - parameter n * coordinate ij.2)) / vandermonde n

theorem permutation_seed (e : Equiv.Perm (Fin n)) (μ : Fin n → ℕ) :
    permutation n e (seed μ) =
      (∏ i, coordinate (e i) ^ μ i) *
        (∏ ij ∈ pairs n, (coordinate (e ij.1) - parameter n * coordinate (e ij.2))) /
        (∏ ij ∈ pairs n, (coordinate (e ij.1) - coordinate (e ij.2))) := by
  simp [seed, vandermonde, map_prod]

def symmetrization (μ : Fin n → ℕ) : Functions n :=
  ∑ e : Equiv.Perm (Fin n), permutation n e (seed μ)

theorem permutation_symmetrization (e : Equiv.Perm (Fin n)) (μ : Fin n → ℕ) :
    permutation n e (symmetrization μ) = symmetrization μ := by
  rw [symmetrization, map_sum]
  change (∑ f : Equiv.Perm (Fin n), (permutation n e * permutation n f) (seed μ)) = _
  simp_rw [← map_mul]
  exact Equiv.sum_comp (Equiv.mulLeft e) (fun f => permutation n f (seed μ))

/-- Macdonald III.2 (2.1), as a fully specified rational function. It is a
Hall--Littlewood expression for a weakly decreasing zero-padded tuple. -/
def hallLittlewood (μ : Fin n → ℕ) : Functions n :=
  symmetrization μ / coefficient n (normalization μ)

theorem permutation_hallLittlewood (e : Equiv.Perm (Fin n)) (μ : Fin n → ℕ) :
    permutation n e (hallLittlewood μ) = hallLittlewood μ := by
  rw [hallLittlewood, map_div₀, permutation_symmetrization, permutation_coefficient]

end Feit.HallLittlewoodFractionR3
