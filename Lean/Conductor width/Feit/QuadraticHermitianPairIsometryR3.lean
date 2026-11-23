import Feit.SignedHermitianCoefficientRatiosR3
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Explicit orthonormal coordinates on a two-coordinate Hermitian reversing
block over an actual finite quadratic field. A trace-one scalar and a norm
minus-one unit construct the basis, including in characteristic two. No
classification of Hermitian forms and no division by two is used. -/

noncomputable section
namespace Feit.QuadraticHermitianPairIsometryR3
open QuadraticFiniteFieldTraceOneR2 SignedHermitianCoefficientRatiosR3

variable (F K : Type*) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K = 2)

/-- The actual two-coordinate block of a reversing Hermitian matrix. -/
def pairForm (c : K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j => if i = j then 0 else if i = 0 then c else sigma F K hquad c

/-- Columns (1,delta/c) and (1,-sigma(delta)/c) have norms 1 and -1. -/
def pairBasis (c : K) : Matrix (Fin 2) (Fin 2) K :=
  fun i j => if i = 0 then 1 else
    if j = 0 then delta F K hquad / c else -sigma F K hquad (delta F K hquad) / c

theorem pairBasis_gram (c : K) (hc : c ≠ 0) :
    ((pairBasis F K hquad c).map (sigma F K hquad)).transpose *
      pairForm F K hquad c * pairBasis F K hquad c =
        Matrix.diagonal (fun i : Fin 2 => if i = 0 then (1 : K) else -1) := by
  have hsc : sigma F K hquad c ≠ 0 := by simpa only [map_zero] using (sigma F K hquad).injective.ne hc
  have hd : sigma F K hquad (delta F K hquad) = 1 - delta F K hquad := by
    linear_combination delta_add_sigma F K hquad
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairBasis, pairForm, Matrix.mul_apply, Fin.sum_univ_two, hd, -sigma_apply] <;>
    field_simp [hc, hsc] <;> ring

theorem pairBasis_det (c : K) :
    (pairBasis F K hquad c).det = -(c⁻¹) := by
  have hd : sigma F K hquad (delta F K hquad) = 1 - delta F K hquad := by
    linear_combination delta_add_sigma F K hquad
  simp [Matrix.det_fin_two, pairBasis, hd, div_eq_mul_inv, -sigma_apply]
  ring

def minusOneUnit : Kˣ :=
  (exists_norm_unit F K hquad (-1) (neg_ne_zero.mpr one_ne_zero)
    (by rw [map_neg, map_one])).choose

theorem minusOneUnit_norm :
    sigma F K hquad (minusOneUnit F K hquad : K) * (minusOneUnit F K hquad : K) = -1 :=
  (exists_norm_unit F K hquad (-1) (neg_ne_zero.mpr one_ne_zero)
    (by rw [map_neg, map_one])).choose_spec

def pairScale : Matrix (Fin 2) (Fin 2) K :=
  Matrix.diagonal (fun i => if i = 0 then 1 else (minusOneUnit F K hquad : K))

/-- The explicit orthonormal coordinate matrix. -/
def pairIsometryMatrix (c : K) : Matrix (Fin 2) (Fin 2) K :=
  pairBasis F K hquad c * pairScale F K hquad

theorem pairIsometryMatrix_gram (c : K) (hc : c ≠ 0) :
    ((pairIsometryMatrix F K hquad c).map (sigma F K hquad)).transpose *
      pairForm F K hquad c * pairIsometryMatrix F K hquad c = 1 := by
  have he : ((pairIsometryMatrix F K hquad c).map (sigma F K hquad)).transpose *
      pairForm F K hquad c * pairIsometryMatrix F K hquad c =
        ((pairScale F K hquad).map (sigma F K hquad)).transpose *
          (((pairBasis F K hquad c).map (sigma F K hquad)).transpose *
            pairForm F K hquad c * pairBasis F K hquad c) * pairScale F K hquad := by
    simp only [pairIsometryMatrix, Matrix.map_mul, Matrix.transpose_mul, mul_assoc]
  rw [he, pairBasis_gram F K hquad c hc]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairScale, Matrix.mul_apply, Matrix.diagonal_apply,
      minusOneUnit_norm, -sigma_apply]

theorem pairIsometryMatrix_isUnit (c : K) (hc : c ≠ 0) :
    IsUnit (pairIsometryMatrix F K hquad c) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr
    (Matrix.isUnit_det_of_left_inverse (pairIsometryMatrix_gram F K hquad c hc))

/-- A genuine matrix unit, with invertibility derived from its Gram equation. -/
def pairIsometry (c : K) (hc : c ≠ 0) : (Matrix (Fin 2) (Fin 2) K)ˣ :=
  (pairIsometryMatrix_isUnit F K hquad c hc).unit

theorem pairIsometry_val (c : K) (hc : c ≠ 0) :
    (pairIsometry F K hquad c hc).val = pairIsometryMatrix F K hquad c :=
  (pairIsometryMatrix_isUnit F K hquad c hc).unit_spec

theorem pairIsometry_gram (c : K) (hc : c ≠ 0) :
    (((pairIsometry F K hquad c hc).val).map (sigma F K hquad)).transpose *
      pairForm F K hquad c * (pairIsometry F K hquad c hc).val = 1 := by
  rw [pairIsometry_val]
  exact pairIsometryMatrix_gram F K hquad c hc

end Feit.QuadraticHermitianPairIsometryR3
