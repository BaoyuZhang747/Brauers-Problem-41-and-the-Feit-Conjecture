import Feit.TypeA4LongestWordUnitR13
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Actual adjacent generator conjugacy, and its determinant consequence for
every matrix representation of the same type-A4 quotient. The ten-letter
word gives the twentieth power for its square, without a component formula. -/
noncomputable section
namespace Feit.TypeA4GeneratorDeterminantR13
open CoxeterHeckePresentationR2 TypeA4LongestWordR13 TypeA4LongestWordUnitR13

variable {R : Type*} [Field R]

def adjacentUnit (q : R) (hq : q ≠ 0) (i j : Fin 4) : (TypeA R 5 q)ˣ :=
  simpleUnit q hq i * simpleUnit q hq j

theorem adjacentUnit_conjugates (q : R) (hq : q ≠ 0) (i j : Fin 4)
    (hij : CoxeterMatrix.A 4 i j = 3) :
    (adjacentUnit q hq i j).val * simple q i *
      ((adjacentUnit q hq i j)⁻¹).val = simple q j := by
  have hb : (adjacentUnit q hq i j).val * simple q i =
      simple q j * (adjacentUnit q hq i j).val := by
    change (simple q i * simple q j) * simple q i =
      simple q j * (simple q i * simple q j)
    simpa only [simple, mul_assoc] using
      braid_three R (CoxeterMatrix.A 4) (fun _ => q) i j hij
  rw [hb, mul_assoc, Units.mul_inv, mul_one]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem det_adjacent (q : R) (hq : q ≠ 0)
    (rho : TypeA R 5 q →ₐ[R] Matrix I I R) (i j : Fin 4)
    (hij : CoxeterMatrix.A 4 i j = 3) :
    Matrix.det (rho (simple q i)) = Matrix.det (rho (simple q j)) := by
  have hc := congrArg (fun z => Matrix.det (rho z))
    (adjacentUnit_conjugates q hq i j hij)
  calc
    Matrix.det (rho (simple q i)) =
        Matrix.det (rho (adjacentUnit q hq i j).val * rho (simple q i) *
          rho ((adjacentUnit q hq i j)⁻¹).val) := by
      symm
      exact Matrix.det_units_conj
        (Units.map rho.toMonoidHom (adjacentUnit q hq i j)) (rho (simple q i))
    _ = Matrix.det (rho (simple q j)) := by
      simpa only [map_mul] using hc

theorem det_simple (q : R) (hq : q ≠ 0)
    (rho : TypeA R 5 q →ₐ[R] Matrix I I R) (i : Fin 4) :
    Matrix.det (rho (simple q i)) = Matrix.det (rho (simple q 0)) := by
  have h01 := det_adjacent q hq rho 0 1 (by decide)
  have h12 := det_adjacent q hq rho 1 2 (by decide)
  have h23 := det_adjacent q hq rho 2 3 (by decide)
  fin_cases i
  · rfl
  · exact h01.symm
  · exact h12.symm.trans h01.symm
  · exact h23.symm.trans (h12.symm.trans h01.symm)

theorem det_delta (q : R) (hq : q ≠ 0)
    (rho : TypeA R 5 q →ₐ[R] Matrix I I R) :
    Matrix.det (rho (delta q)) = Matrix.det (rho (simple q 0)) ^ 10 := by
  simp only [delta, longestWord, word_cons, word_nil, map_mul, map_one,
    Matrix.det_mul, Matrix.det_one, det_simple q hq rho,
    pow_succ, pow_zero, mul_assoc, mul_one, one_mul]

theorem det_delta_sq (q : R) (hq : q ≠ 0)
    (rho : TypeA R 5 q →ₐ[R] Matrix I I R) :
    Matrix.det (rho (delta q ^ 2)) = Matrix.det (rho (simple q 0)) ^ 20 := by
  rw [map_pow, Matrix.det_pow, det_delta q hq rho, ← pow_mul]

end Feit.TypeA4GeneratorDeterminantR13
