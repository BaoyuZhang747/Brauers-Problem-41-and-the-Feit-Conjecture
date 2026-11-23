import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.LinearAlgebra.Dimension.Finite

/-! Concrete finite homogeneous symmetric coefficient spaces. Every coordinate
is the coefficient of an actual degree-d monomial. No distinguished polynomial
family, transition matrix, or basis assertion is an input to this construction.
-/
noncomputable section
open scoped BigOperators
namespace Feit.FiniteHomogeneousSymmetricR3
open MvPolynomial

/-- The finite set of actual degree-d exponent vectors in n variables. -/
def Exponents (n d : ℕ) := {a : Fin n →₀ ℕ // a.degree = d}

instance (n d : ℕ) : Fintype (Exponents n d) :=
  (Finsupp.finite_of_degree_eq (σ := Fin n) d).fintype

/-- Finite zero-padded weakly decreasing row tuples of total size d. -/
def Shapes (n d : ℕ) := {μ : Fin n → Fin (d + 1) //
  Antitone μ ∧ ∑ i, (μ i).val = d}

instance (n d : ℕ) : Fintype (Shapes n d) := inferInstanceAs (Fintype {μ : Fin n → Fin (d + 1) //
  Antitone μ ∧ ∑ i, (μ i).val = d})

def rows {n d : ℕ} (μ : Shapes n d) : Fin n → ℕ := fun i => (μ.val i).val

theorem rows_antitone {n d : ℕ} (μ : Shapes n d) : Antitone (rows μ) :=
  fun _ _ hij => μ.property.1 hij

@[simp] theorem sum_rows {n d : ℕ} (μ : Shapes n d) : ∑ i, rows μ i = d :=
  μ.property.2

variable (R : Type*) [CommSemiring R] (n d : ℕ)

/-- The literal intersection of homogeneity and permutation invariance. -/
def space : Submodule R (MvPolynomial (Fin n) R) :=
  homogeneousSubmodule (Fin n) R d ⊓ (symmetricSubalgebra (Fin n) R).toSubmodule

@[simp] theorem mem_space (p : MvPolynomial (Fin n) R) :
    p ∈ space R n d ↔ p.IsHomogeneous d ∧ p.IsSymmetric := Iff.rfl

/-- Finite monomial coefficient coordinates on the full homogeneous space. -/
def homogeneousCoordinates : homogeneousSubmodule (Fin n) R d →ₗ[R] (Exponents n d → R) :=
  LinearMap.pi fun a => (lcoeff R a.val).comp (homogeneousSubmodule (Fin n) R d).subtype

@[simp] theorem homogeneousCoordinates_apply
    (p : homogeneousSubmodule (Fin n) R d) (a : Exponents n d) :
    homogeneousCoordinates R n d p a = coeff a.val p.val := rfl

theorem homogeneousCoordinates_injective : Function.Injective (homogeneousCoordinates R n d) := by
  intro p q h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = d
  · exact congrFun h (⟨a,ha⟩ : Exponents n d)
  · rw [p.property.coeff_eq_zero ha, q.property.coeff_eq_zero ha]

/-- Restriction of the same coordinates to the actual symmetric subspace. -/
def coordinates : space R n d →ₗ[R] (Exponents n d → R) :=
  LinearMap.pi fun a => (lcoeff R a.val).comp (space R n d).subtype

@[simp] theorem coordinates_apply (p : space R n d) (a : Exponents n d) :
    coordinates R n d p a = coeff a.val p.val := rfl

theorem coordinates_injective : Function.Injective (coordinates R n d) := by
  intro p q h
  apply Subtype.ext
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = d
  · exact congrFun h (⟨a,ha⟩ : Exponents n d)
  · rw [p.property.1.coeff_eq_zero ha, q.property.1.coeff_eq_zero ha]

/-- Equality in the finite coefficient space is literal polynomial equality. -/
theorem ext_coefficients (p q : space R n d)
    (h : ∀ a : Exponents n d, coeff a.val p.val = coeff a.val q.val) : p = q :=
  coordinates_injective R n d (funext h)

/-- Actual reconstruction from the finite list of homogeneous coefficients. -/
def reconstruction (c : Exponents n d → R) : MvPolynomial (Fin n) R :=
  ∑ a : Exponents n d, monomial a.val (c a)

theorem reconstruction_homogeneous (c : Exponents n d → R) :
    (reconstruction R n d c).IsHomogeneous d := by
  exact IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_monomial (c a) a.property

theorem coeff_reconstruction (c : Exponents n d → R) (a : Exponents n d) :
    coeff a.val (reconstruction R n d c) = c a := by
  classical
  simp only [reconstruction, coeff_sum, coeff_monomial]
  have he : ∀ b : Exponents n d, (b.val = a.val) ↔ b = a := fun _ => Subtype.val_inj
  simp only [he]
  simp

theorem reconstruction_coordinates (p : homogeneousSubmodule (Fin n) R d) :
    reconstruction R n d (homogeneousCoordinates R n d p) = p.val := by
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = d
  · exact coeff_reconstruction R n d _ ⟨a,ha⟩
  · rw [(reconstruction_homogeneous R n d _).coeff_eq_zero ha, p.property.coeff_eq_zero ha]

/-- Homogeneous polynomials are exactly finite coefficient vectors. -/
def homogeneousEquiv : homogeneousSubmodule (Fin n) R d ≃ₗ[R] (Exponents n d → R) :=
  LinearEquiv.ofBijective (homogeneousCoordinates R n d) ⟨homogeneousCoordinates_injective R n d, by
    intro c
    refine ⟨⟨reconstruction R n d c, reconstruction_homogeneous R n d c⟩, ?_⟩
    funext a
    exact coeff_reconstruction R n d c a⟩

section Field
variable (K : Type*) [Field K]

instance : Module.Finite K (space K n d) :=
  Module.Finite.of_injective (coordinates K n d) (coordinates_injective K n d)

theorem finrank_le : Module.finrank K (space K n d) ≤ Fintype.card (Exponents n d) := by
  simpa using LinearMap.finrank_le_finrank_of_injective (coordinates_injective K n d)

end Field
end Feit.FiniteHomogeneousSymmetricR3
