import Feit.ConductorWidthUnitaryIsotropic

/-! Explicit determinant-one Weyl and diagonal matrices preserving the
original reversing Hermitian form. These move its nonzero isotropic vectors. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthUnitaryHeisenberg
open ConductorWidthUnitary QuadraticFiniteFieldTraceOneR2

variable (q : ℕ) [Fact q.Prime]

def weylMatrix : Matrix (Fin 3) (Fin 3) (QuadraticField q) :=
  !![0, 0, 1; 0, -1, 0; 1, 0, 0]

def weylUnit : (Matrix (Fin 3) (Fin 3) (QuadraticField q))ˣ where
  val := weylMatrix q
  inv := weylMatrix q
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylMatrix, Matrix.mul_apply, Fin.sum_univ_three]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [weylMatrix, Matrix.mul_apply, Fin.sum_univ_three]

theorem weylUnit_det : Matrix.det (weylUnit q).val = 1 := by
  simp [weylUnit, weylMatrix, Matrix.det_fin_three]

theorem weylUnit_gram : (((weylUnit q).val).map (frob q)).transpose * reversingGram q *
    (weylUnit q).val = reversingGram q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylUnit, weylMatrix, reversingGram, Matrix.mul_apply, Fin.sum_univ_three,
      -sigma_apply]

def torusMatrix (s : (QuadraticField q)ˣ) : Matrix (Fin 3) (Fin 3) (QuadraticField q) :=
  Matrix.diagonal ![(frob q s.val)⁻¹, frob q s.val / s.val, s.val]

def torusUnit (s : (QuadraticField q)ˣ) :
    (Matrix (Fin 3) (Fin 3) (QuadraticField q))ˣ where
  val := torusMatrix q s
  inv := Matrix.diagonal ![frob q s.val, s.val / frob q s.val, s.val⁻¹]
  val_inv := by
    have hf : frob q s.val ≠ 0 := (map_ne_zero (frob q)).mpr s.ne_zero
    rw [torusMatrix, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hf, s.ne_zero]
  inv_val := by
    have hf : frob q s.val ≠ 0 := (map_ne_zero (frob q)).mpr s.ne_zero
    rw [torusMatrix, Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hf, s.ne_zero]

theorem torusUnit_det (s : (QuadraticField q)ˣ) : Matrix.det (torusUnit q s).val = 1 := by
  have hf : frob q s.val ≠ 0 := (map_ne_zero (frob q)).mpr s.ne_zero
  simp only [torusUnit, torusMatrix, Matrix.det_diagonal, Fin.prod_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hf, s.ne_zero]

theorem torusUnit_gram (s : (QuadraticField q)ˣ) :
    (((torusUnit q s).val).map (frob q)).transpose * reversingGram q *
      (torusUnit q s).val = reversingGram q := by
  have hf : frob q s.val ≠ 0 := (map_ne_zero (frob q)).mpr s.ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusUnit, torusMatrix, reversingGram, Matrix.mul_apply, Fin.sum_univ_three,
      map_div₀, frob_frob, hf, s.ne_zero, -sigma_apply]

theorem weylUnit_first : (weylUnit q).val.mulVec ![1, 0, 0] = ![0, 0, 1] := by
  ext i
  fin_cases i <;> simp [weylUnit, weylMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem torusUnit_first (s : (QuadraticField q)ˣ) :
    (torusUnit q s).val.mulVec ![1, 0, 0] = ![(frob q s.val)⁻¹, 0, 0] := by
  ext i
  fin_cases i <;> simp [torusUnit, torusMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

theorem matrixUnit_last (hq : Admissible q) (u : H q) :
    (matrixUnit q hq u).val.mulVec ![0, 0, 1] =
      ![entryB q u, -frob q (entryA q u), 1] := by
  rw [matrixUnit_val]
  ext i
  fin_cases i <;> simp [rawMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

end Feit.ConductorWidthUnitaryHeisenberg
