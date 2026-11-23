import Feit.FieldPrimeCyclicTwelveMatricesR32

/-! Remaining literal small matrices in the E8 table: M6 and J3 in
characteristic three. Block embeddings into SL5 remain separate. -/
noncomputable section
namespace Feit.E8SixthAndJordanThreeR37
open Matrix
open scoped MatrixGroups
set_option Elab.async false

variable {k : Type*} [Field k]

def sixth : SL(2, k) :=
  ⟨!![0, -1; 1, 1], by simp [Matrix.det_fin_two_of]⟩

theorem sixth_cube :
    (((sixth : SL(2, k)) ^ 3 : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = -1 := by
  change (!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) k) ^ 3 = -1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem sixth_six : (sixth : SL(2, k)) ^ 6 = 1 := by
  apply Subtype.ext
  change (((sixth : SL(2, k)) ^ 6 : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = 1
  rw [show 6 = 3 + 3 from rfl, pow_add, SpecialLinearGroup.coe_mul, sixth_cube]
  simp

theorem sixth_square_ne_one : (sixth : SL(2, k)) ^ 2 ≠ 1 := by
  intro h
  have he := congrArg (fun g : SL(2, k) => g 1 0) h
  change ((!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) k) ^ 2) 1 0 = 0 at he
  norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_succ] at he

/-- The displayed M6 has order six in odd characteristic, in particular p > 3. -/
theorem sixth_order (hodd : (2 : k) ≠ 0) : orderOf (sixth : SL(2, k)) = 6 := by
  have hcube : (sixth : SL(2, k)) ^ 3 ≠ 1 := by
    intro h
    have he := congrArg (fun g : SL(2, k) => g 0 0) h
    change (((sixth : SL(2, k)) ^ 3 : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 0 0 = 1 at he
    rw [sixth_cube] at he
    have hn : (-1 : k) = 1 := by simpa using he
    apply hodd
    calc
      (2 : k) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hn]
      _ = 0 := by ring
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide : 0 < 6) sixth_six
  intro p hp hd
  rcases hp.dvd_mul.mp (show p ∣ 2 * 3 from hd) with htwo | hthree
  · have he : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp htwo
    subst p
    exact hcube
  · have he : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hthree
    subst p
    exact sixth_square_ne_one

theorem jordan_three_cube [CharP k 3] :
    (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k)) ^ 3 = 1 := by
  have hthree : (3 : k) = 0 := CharP.cast_eq_zero k 3
  apply Subtype.ext
  change (!![1, 1, 0; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k) ^ 3 = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ, hthree] <;>
    exact hthree

/-- The reused literal J3 has order three in characteristic three. -/
theorem jordan_three_order [CharP k 3] :
    orderOf (FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent (0 : k)) = 3 := by
  apply orderOf_eq_prime jordan_three_cube
  intro h
  have he := congrArg (fun g : SL(3, k) => g 0 1) h
  simpa [FieldPrimeCyclicTwelveMatricesR32.charTwoUnipotent] using he

end Feit.E8SixthAndJordanThreeR37
