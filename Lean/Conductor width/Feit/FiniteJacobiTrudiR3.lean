import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! Actual finite Jacobi--Trudi polynomials.

Macdonald, Symmetric Functions and Hall Polynomials, second edition (1995),
I.3 (3.4), p.41, gives the determinant with entries h_(lambda_i-i+j), with
h_0=1 and h_d=0 for d<0. We use the existing finite-variable complete
homogeneous polynomials. For a genuine Young diagram the row lengths are the
literal partition and no character family is supplied as data. This module
constructs only polynomials; it asserts no Specht, Green, or unipotent-character
identification. Zero-based row and column indices give the same differences.
-/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteJacobiTrudiR3

variable (σ : Type*) [Fintype σ] [DecidableEq σ]
variable (R : Type*) [CommRing R]

/-- Complete homogeneous polynomial with the required signed-index convention. -/
def h (d : ℤ) : MvPolynomial σ R :=
  if 0 ≤ d then MvPolynomial.hsymm σ R d.toNat else 0

@[simp] theorem h_natCast (d : ℕ) : h σ R (d : ℤ) = MvPolynomial.hsymm σ R d := by
  simp [h]

@[simp] theorem h_zero : h σ R 0 = 1 := by
  simp [h]

theorem h_of_neg (d : ℤ) (hd : d < 0) : h σ R d = 0 := by
  simp [h, not_le.mpr hd]

theorem h_isSymmetric (d : ℤ) : (h σ R d).IsSymmetric := by
  unfold h
  split_ifs
  · exact MvPolynomial.hsymm_isSymmetric σ R _
  · exact MvPolynomial.IsSymmetric.zero

variable {S : Type*} [CommRing S]

theorem map_h (f : R →+* S) (d : ℤ) :
    MvPolynomial.map f (h σ R d) = h σ S d := by
  unfold h
  split_ifs
  · exact MvPolynomial.map_hsymm σ R _ f
  · exact map_zero _

variable {τ : Type*} [Fintype τ] [DecidableEq τ]

theorem rename_h (e : σ ≃ τ) (d : ℤ) :
    MvPolynomial.rename e (h σ R d) = h τ R d := by
  unfold h
  split_ifs
  · exact MvPolynomial.rename_hsymm σ R _ e
  · exact map_zero _

variable {r : ℕ}

def matrix (μ : Fin r → ℕ) : Matrix (Fin r) (Fin r) (MvPolynomial σ R) :=
  fun i j => h σ R ((μ i : ℤ) - (i.val : ℤ) + (j.val : ℤ))

/-- The finite determinant, defined even before any partition condition is imposed. -/
def jacobiTrudi (μ : Fin r → ℕ) : MvPolynomial σ R :=
  Matrix.det (matrix σ R μ)

theorem map_jacobiTrudi (f : R →+* S) (μ : Fin r → ℕ) :
    MvPolynomial.map f (jacobiTrudi σ R μ) = jacobiTrudi σ S μ := by
  unfold jacobiTrudi
  rw [RingHom.map_det]
  congr 1
  exact funext fun i => funext fun j => map_h σ R f _

theorem rename_jacobiTrudi (e : σ ≃ τ) (μ : Fin r → ℕ) :
    MvPolynomial.rename e (jacobiTrudi σ R μ) = jacobiTrudi τ R μ := by
  unfold jacobiTrudi
  rw [AlgHom.map_det]
  congr 1
  exact funext fun i => funext fun j => rename_h σ R e _

theorem jacobiTrudi_isSymmetric (μ : Fin r → ℕ) :
    (jacobiTrudi σ R μ).IsSymmetric :=
  fun e => rename_jacobiTrudi σ R e μ

@[simp] theorem jacobiTrudi_empty (μ : Fin 0 → ℕ) : jacobiTrudi σ R μ = 1 :=
  Matrix.det_fin_zero

@[simp] theorem jacobiTrudi_single (μ : Fin 1 → ℕ) :
    jacobiTrudi σ R μ = MvPolynomial.hsymm σ R (μ 0) := by
  rw [jacobiTrudi, Matrix.det_fin_one]
  simp [matrix]

/-- Appending a zero row does not change the determinant. This is the actual
padding stabilization, proved by expansion in the final row. -/
theorem jacobiTrudi_snoc_zero (μ : Fin r → ℕ) :
    jacobiTrudi σ R (Fin.snoc μ 0) = jacobiTrudi σ R μ := by
  have hminor : (matrix σ R (Fin.snoc μ 0)).submatrix
      (Fin.last r).succAbove (Fin.last r).succAbove = matrix σ R μ := by
    ext i j
    simp [Matrix.submatrix_apply, matrix, Fin.succAbove_last]
  have hoff (j : Fin (r + 1)) (hj : j ≠ Fin.last r) :
      matrix σ R (Fin.snoc μ 0) (Fin.last r) j = 0 := by
    apply h_of_neg
    simp only [Fin.snoc_last, Nat.cast_zero, Fin.val_last]
    have hlt : j.val < r := by
      have hne : j.val ≠ r := fun he => hj (Fin.ext he)
      omega
    omega
  unfold jacobiTrudi
  rw [Matrix.det_succ_row _ (Fin.last r), Finset.sum_eq_single (Fin.last r)]
  · rw [hminor]
    have heven : Even (r + r) := ⟨r, rfl⟩
    simp [matrix, heven.neg_one_pow]
  · intro j _ hj
    rw [hoff j hj, mul_zero, zero_mul]
  · simp

/-- The Schur polynomial of a literal Young diagram in the finite variable set. -/
def schur (μ : YoungDiagram) : MvPolynomial σ R :=
  jacobiTrudi σ R (fun i : Fin (μ.colLen 0) => μ.rowLen i.val)

theorem schur_isSymmetric (μ : YoungDiagram) : (schur σ R μ).IsSymmetric :=
  jacobiTrudi_isSymmetric σ R _

theorem map_schur (f : R →+* S) (μ : YoungDiagram) :
    MvPolynomial.map f (schur σ R μ) = schur σ S μ :=
  map_jacobiTrudi σ R f _

theorem rename_schur (e : σ ≃ τ) (μ : YoungDiagram) :
    MvPolynomial.rename e (schur σ R μ) = schur τ R μ :=
  rename_jacobiTrudi σ R e _

/-- Integer coefficients give the same polynomial over every commutative ring. -/
theorem schur_from_integer (μ : YoungDiagram) :
    MvPolynomial.map (Int.castRingHom R) (schur σ ℤ μ) = schur σ R μ :=
  map_schur σ ℤ (Int.castRingHom R) μ

end Feit.FiniteJacobiTrudiR3
