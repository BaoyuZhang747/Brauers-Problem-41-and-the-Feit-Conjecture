import Feit.HallLittlewoodHomogeneityR3
import Feit.FiniteSchurHomogeneityR3
import Mathlib.LinearAlgebra.Basis.Basic

/-! Precise universal published inputs for the actual Hall--Littlewood formula.

Macdonald, Symmetric Functions and Hall Polynomials, second edition (1995),
III.1 (1.5), printed207, gives coefficientwise normalization divisibility;
III.2 (2.6)--(2.7), printed209, gives the integral basis statement (with the
finite Schur basis from I.3, printed40--41). The definitions below assert no
inhabitants. They concern the already constructed literal rational formula,
not a freely supplied polynomial family. Conditional constructions derive the
normalized polynomial, its exact fraction identity, homogeneity and symmetry,
then actual integral Schur coefficients by basis coordinates.

No diagonal/dominance, positivity, character, label or staircase assertion is
included in these types or inferred from them. Specialization of the resulting
integral polynomial identities is valid; specialization of a fraction field or
of a basis is not claimed here.
-/
noncomputable section
open scoped BigOperators
namespace Feit.HallLittlewoodIntegralBasisInputR3
open MvPolynomial HallLittlewoodFractionR3 HallLittlewoodPolynomialNumeratorR3
open HallLittlewoodHomogeneityR3 FiniteHomogeneousSymmetricR3
open HomogeneousPolynomialDivisionR3 FiniteSchurHomogeneityR3

/-- Exact universal Macdonald III.1 (1.5), solely for the actual formula.
No inhabitant is postulated or constructed in this module. -/
def NormalizationDivisibilityInput : Prop :=
  ∀ (n d : ℕ) (μ : Shapes n d),
    (C (normalization (rows μ)) : Polynomials n) ∣ numeratorPolynomial (rows μ)

variable (h : NormalizationDivisibilityInput) {n d : ℕ}

def polynomial (μ : Shapes n d) : Polynomials n := Classical.choose (h n d μ)

theorem normalization_mul_polynomial (μ : Shapes n d) :
    numeratorPolynomial (rows μ) = C (normalization (rows μ)) * polynomial h μ :=
  Classical.choose_spec (h n d μ)

theorem map_polynomial (μ : Shapes n d) :
    algebraMap (Polynomials n) (Functions n) (polynomial h μ) = hallLittlewood (rows μ) := by
  have he := congrArg (algebraMap (Polynomials n) (Functions n)) (normalization_mul_polynomial h μ)
  rw [map_numeratorPolynomial, map_mul] at he
  change symmetrization (rows μ) = coefficient n (normalization (rows μ)) *
    algebraMap (Polynomials n) (Functions n) (polynomial h μ) at he
  rw [hallLittlewood, eq_div_iff (coefficient_normalization_ne_zero (rows μ))]
  exact (mul_comm _ _).trans he.symm

theorem polynomial_unique (μ : Shapes n d) (p : Polynomials n)
    (hp : algebraMap (Polynomials n) (Functions n) p = hallLittlewood (rows μ)) :
    p = polynomial h μ :=
  (IsFractionRing.injective (Polynomials n) (Functions n)) (hp.trans (map_polynomial h μ).symm)

theorem polynomial_homogeneous (μ : Shapes n d) : (polynomial h μ).IsHomogeneous d := by
  have h0 : (C (normalization (rows μ)) : Polynomials n) ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.C_injective (Fin n) Coeff)).mpr (normalization_ne_zero _)
  apply homogeneous_of_mul (isHomogeneous_C _ _) h0
  rw [← normalization_mul_polynomial]
  simpa only [zero_add, sum_rows] using numeratorPolynomial_homogeneous (rows μ)

theorem polynomial_symmetric (μ : Shapes n d) : (polynomial h μ).IsSymmetric := by
  intro e
  apply IsFractionRing.injective (Polynomials n) (Functions n)
  rw [← permutation_algebraMap, map_polynomial, permutation_hallLittlewood]

def vector (μ : Shapes n d) : space Coeff n d :=
  ⟨polynomial h μ, polynomial_homogeneous h μ, polynomial_symmetric h μ⟩

@[simp] theorem vector_val (μ : Shapes n d) : (vector h μ).val = polynomial h μ := rfl

/-- Exact integral basis statement for the uniquely specified actual lifts.
The divisibility proof is used only to construct those lifts; it supplies no
additional freely variable family. No inhabitant is postulated here. -/
def IntegralBasisInput : Prop :=
  ∀ n d, LinearIndependent Coeff (vector h (n:=n) (d:=d)) ∧
    Submodule.span Coeff (Set.range (vector h (n:=n) (d:=d))) = ⊤

variable (hb : IntegralBasisInput h)

def basis (n d : ℕ) : Module.Basis (Shapes n d) Coeff (space Coeff n d) :=
  Module.Basis.mk (hb n d).1 (by rw [(hb n d).2])

@[simp] theorem basis_apply (μ : Shapes n d) : basis h hb n d μ = vector h μ :=
  Module.Basis.mk_apply _ _ μ

/-- Genuine integral Schur-to-Hall--Littlewood coordinates. -/
def schurCoefficient (ν μ : Shapes n d) : Coeff :=
  (basis h hb n d).repr (schurVector Coeff n d ν) μ

theorem schur_expansion (ν : Shapes n d) :
    ∑ μ : Shapes n d, C (schurCoefficient h hb ν μ) * polynomial h μ =
      FiniteJacobiTrudiR3.jacobiTrudi (Fin n) Coeff (rows ν) := by
  have he := congrArg (fun p : space Coeff n d => p.val)
    ((basis h hb n d).sum_repr (schurVector Coeff n d ν))
  simpa [schurCoefficient, MvPolynomial.smul_eq_C_mul] using he

/-- This is specialization of a proved integral polynomial identity, not a map
out of the rational-function field or a specialized basis assertion. -/
theorem specialize_schur_expansion {S : Type*} [CommRing S] (f : Coeff →+* S)
    (ν : Shapes n d) :
    ∑ μ : Shapes n d, C (f (schurCoefficient h hb ν μ)) *
      MvPolynomial.map f (polynomial h μ) =
      FiniteJacobiTrudiR3.jacobiTrudi (Fin n) S (rows ν) := by
  have he := congrArg (MvPolynomial.map f) (schur_expansion h hb ν)
  simpa [FiniteJacobiTrudiR3.map_jacobiTrudi, map_sum] using he

end Feit.HallLittlewoodIntegralBasisInputR3
