import Feit.SL2BruhatCoordinatesR19
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Tactic.NormNum

/-! The displayed prime-field matrices in exc:field-g2-f4.
Only their literal identities and exact orders are proved here. Injective
root/subsystem maps into the original group are a separate cited boundary.
The characteristic-two calculation uses the stated antidiagonal form. -/
noncomputable section
namespace Feit.FieldPrimeCyclicTwelveMatricesR32
open Matrix
open scoped MatrixGroups

variable {k : Type*} [Field k]

def third : SL(2, k) :=
  ⟨!![0, -1; 1, -1], by simp [Matrix.det_fin_two_of]⟩

abbrev quarter : SL(2, k) := (SL2BruhatCoordinatesR19.weyl : SL(2, k))⁻¹

theorem third_cube : (third : SL(2, k)) ^ 3 = 1 := by
  apply Subtype.ext
  change (!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) k) ^ 3 = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem third_order : orderOf (third : SL(2, k)) = 3 := by
  apply orderOf_eq_prime third_cube
  intro h
  have he := congrArg (fun g : SL(2, k) => g 1 0) h
  simpa [third] using he

theorem quarter_square :
    (((quarter : SL(2, k)) ^ 2 : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarter, pow_two, SpecialLinearGroup.coe_mul,
      SL2BruhatCoordinatesR19.weyl_inv_coe, Matrix.mul_fin_two]

theorem quarter_four : (quarter : SL(2, k)) ^ 4 = 1 := by
  apply Subtype.ext
  change (((quarter : SL(2, k)) ^ 4 : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = 1
  rw [show 4 = 2 + 2 from rfl, pow_add, SpecialLinearGroup.coe_mul, quarter_square]
  simp

theorem quarter_order (hodd : (2 : k) ≠ 0) : orderOf (quarter : SL(2, k)) = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    have he := congrArg (fun g : SL(2, k) => g 0 0) h
    change (((quarter : SL(2, k)) ^ 2 : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) 0 0 = 1 at he
    rw [quarter_square] at he
    have hn : (-1 : k) = 1 := by simpa using he
    apply hodd
    calc
      (2 : k) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hn]
      _ = 0 := by ring
  · exact quarter_four

def blockQuarter : SL(3, k) :=
  ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

theorem blockQuarter_four : (blockQuarter : SL(3, k)) ^ 4 = 1 := by
  apply Subtype.ext
  change (!![0, 1, 0; -1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k) ^ 4 = 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

theorem blockQuarter_order (hodd : (2 : k) ≠ 0) :
    orderOf (blockQuarter : SL(3, k)) = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    have he := congrArg (fun g : SL(3, k) => g 0 0) h
    change ((!![0, 1, 0; -1, 0, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k) ^ 2) 0 0 = 1 at he
    have hn : (-1 : k) = 1 := by
      simpa [pow_two, Matrix.mul_apply, Fin.sum_univ_succ] using he
    apply hodd
    calc
      (2 : k) = 1 + 1 := by norm_num
      _ = -1 + 1 := by rw [hn]
      _ = 0 := by ring
  · exact blockQuarter_four

theorem blockQuarter_gram (sigma : k ≃+* k) :
    (((blockQuarter : SL(3, k)) : Matrix (Fin 3) (Fin 3) k).map sigma).transpose *
      ((blockQuarter : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockQuarter, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.transpose_apply, Matrix.map_apply]

def charTwoUnipotent (c : k) : SL(3, k) :=
  ⟨!![1, 1, c; 0, 1, 1; 0, 0, 1], by simp [Matrix.det_fin_three]⟩

def antiGram : Matrix (Fin 3) (Fin 3) k := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

theorem antiGram_square : (antiGram : Matrix (Fin 3) (Fin 3) k) * antiGram = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [antiGram, Matrix.mul_fin_three]

theorem charTwo_square [CharP k 2] (c : k) :
    (((charTwoUnipotent c) ^ 2 : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) =
      !![1, 0, 1; 0, 1, 0; 0, 0, 1] := by
  have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
  change (!![1, 1, c; 0, 1, 1; 0, 0, 1] : Matrix (Fin 3) (Fin 3) k) ^ 2 = _
  have hcc : c + (1 + c) = 1 := by
    calc
      c + (1 + c) = 1 + (2 : k) * c := by ring
      _ = 1 := by rw [htwo]; simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_succ, ← two_mul, htwo]
  all_goals first | exact htwo | exact hcc

theorem charTwo_four [CharP k 2] (c : k) : charTwoUnipotent c ^ 4 = 1 := by
  have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
  apply Subtype.ext
  change ((charTwoUnipotent c ^ 4 : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) = 1
  rw [show 4 = 2 + 2 from rfl, pow_add, SpecialLinearGroup.coe_mul, charTwo_square]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_three, ← two_mul, htwo]

theorem charTwo_order [CharP k 2] (c : k) : orderOf (charTwoUnipotent c) = 4 := by
  apply orderOf_eq_prime_pow (p := 2) (n := 1)
  · intro h
    have he := congrArg (fun g : SL(3, k) => g 0 2) h
    change ((charTwoUnipotent c ^ 2 : SL(3, k)) : Matrix (Fin 3) (Fin 3) k) 0 2 = 0 at he
    rw [charTwo_square] at he
    simpa using he
  · exact charTwo_four c

theorem charTwo_gram [CharP k 2] (sigma : k ≃+* k) (c : k)
    (htrace : c + sigma c = 1) :
    (((charTwoUnipotent c : SL(3, k)) : Matrix (Fin 3) (Fin 3) k).map sigma).transpose *
      antiGram * (charTwoUnipotent c : Matrix (Fin 3) (Fin 3) k) = antiGram := by
  have htwo : (2 : k) = 0 := CharP.cast_eq_zero k 2
  have hc : c + (1 + sigma c) = 0 := by
    calc
      c + (1 + sigma c) = (c + sigma c) + 1 := by ring
      _ = 0 := by rw [htrace]; calc
        (1 : k) + 1 = 2 := by norm_num
        _ = 0 := htwo
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [charTwoUnipotent, antiGram, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.transpose_apply, Matrix.map_apply, hc, ← two_mul, htwo]

theorem orthogonal_images_order_twelve {G : Type*} [Group G]
    (e3 e4 : SL(2, k) →* G) (h3 : Function.Injective e3) (h4 : Function.Injective e4)
    (hcomm : ∀ a b, Commute (e3 a) (e4 b)) (hodd : (2 : k) ≠ 0) :
    orderOf (e3 third * e4 quarter) = 12 := by
  have ht : orderOf (e3 third) = 3 := (orderOf_injective e3 h3 third).trans third_order
  have hq : orderOf (e4 quarter) = 4 := (orderOf_injective e4 h4 quarter).trans (quarter_order hodd)
  rw [(hcomm third quarter).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ht, hq]; decide), ht, hq]

end Feit.FieldPrimeCyclicTwelveMatricesR32
