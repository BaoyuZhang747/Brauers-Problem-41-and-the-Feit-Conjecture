import Feit.FieldPrimeCyclicTwelveMatricesR32
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The literal order-five companion block in the E8 table and the
last-coordinate scalar test used for its odd-characteristic carrier.
The original SL5 embeddings and the other displayed blocks are separate. -/
noncomputable section
namespace Feit.E8FifthBlockMatricesR37
open Matrix
open scoped MatrixGroups

variable {k : Type*} [Field k]

def fifthMatrix : Matrix (Fin 4) (Fin 4) k :=
  !![0, 0, 0, -1;
     1, 0, 0, -1;
     0, 1, 0, -1;
     0, 0, 1, -1]

theorem fifth_det : (fifthMatrix : Matrix (Fin 4) (Fin 4) k).det = 1 := by
  norm_num [fifthMatrix, Matrix.det_succ_row_zero, Matrix.det_fin_three,
    Matrix.det_fin_two, Matrix.det_fin_one, Matrix.det_fin_zero,
    Fin.sum_univ_succ, Matrix.submatrix_apply, Fin.castSucc, Fin.castAdd, Fin.castLE,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

def fifth : SL(4, k) := ⟨fifthMatrix, fifth_det⟩

theorem fifth_square :
    ((fifth ^ 2 : SL(4, k)) : Matrix (Fin 4) (Fin 4) k) =
      !![0, 0, -1, 1;
         0, 0, -1, 0;
         1, 0, -1, 0;
         0, 1, -1, 0] := by
  change (fifthMatrix : Matrix (Fin 4) (Fin 4) k) ^ 2 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fifthMatrix, pow_two, Matrix.mul_apply, Fin.sum_univ_succ]

theorem fifth_fourth :
    ((fifth ^ 4 : SL(4, k)) : Matrix (Fin 4) (Fin 4) k) =
      !![-1, 1, 0, 0;
         -1, 0, 1, 0;
         -1, 0, 0, 1;
         -1, 0, 0, 0] := by
  change ((fifth ^ (2 + 2) : SL(4, k)) : Matrix (Fin 4) (Fin 4) k) = _
  rw [pow_add, SpecialLinearGroup.coe_mul, fifth_square]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_succ]

theorem fifth_five : (fifth : SL(4, k)) ^ 5 = 1 := by
  apply Subtype.ext
  change ((fifth ^ 5 : SL(4, k)) : Matrix (Fin 4) (Fin 4) k) = 1
  rw [show 5 = 4 + 1 from rfl, pow_add, pow_one,
    SpecialLinearGroup.coe_mul, fifth_fourth]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [fifth, fifthMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

theorem fifth_order : orderOf (fifth : SL(4, k)) = 5 := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  apply orderOf_eq_prime fifth_five
  intro h
  have he := congrArg (fun g : SL(4, k) => g 1 0) h
  simpa [fifth, fifthMatrix] using he

def blockFive : SL(4, k) × SL(1, k) →* SL(5, k) where
  toFun x := ⟨Matrix.reindex finSumFinEquiv finSumFinEquiv
    (MatrixNormCarrier.block x).val,
    (Matrix.det_reindex_self finSumFinEquiv _).trans (MatrixNormCarrier.block x).property⟩
  map_one' := by
    apply Subtype.ext
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (MatrixNormCarrier.block (1 : SL(4, k) × SL(1, k))).val = 1
    rw [map_one]
    exact (Matrix.reindexRingEquiv k finSumFinEquiv).map_one
  map_mul' x y := by
    apply Subtype.ext
    change Matrix.reindex finSumFinEquiv finSumFinEquiv
      (MatrixNormCarrier.block (x * y)).val = _
    rw [map_mul, SpecialLinearGroup.coe_mul]
    exact (Matrix.reindexRingEquiv k finSumFinEquiv).map_mul _ _

theorem blockFive_injective : Function.Injective (blockFive (k := k)) := by
  intro x y h
  apply MatrixNormCarrier.block_injective
  apply Subtype.ext
  apply (Matrix.reindexRingEquiv k finSumFinEquiv).injective
  exact congrArg Subtype.val h

/-- The same block diagonal companion in five coordinates has order five. -/
theorem fifth_block_order : orderOf
    (blockFive ((fifth : SL(4, k)), (1 : SL(1, k)))) = 5 := by
  calc
    orderOf (blockFive ((fifth : SL(4, k)), (1 : SL(1, k)))) =
        orderOf ((fifth : SL(4, k)), (1 : SL(1, k))) :=
      orderOf_injective blockFive blockFive_injective _
    _ = 5 := by rw [Prod.orderOf, fifth_order, orderOf_one]; simp

/-- The actual last identity coordinate rules out any nonidentity scalar.
Apply this to the fourth-order and unipotent block product, or its powers. -/
theorem block_scalar (u : SL(4, k)) (c : k)
    (h : (blockFive (u, (1 : SL(1, k))) : Matrix (Fin 5) (Fin 5) k) = c • 1) :
    c = 1 ∧ u = 1 := by
  have hc := congrFun (congrFun h (finSumFinEquiv (Sum.inr (0 : Fin 1))))
    (finSumFinEquiv (Sum.inr (0 : Fin 1)))
  have hlast : (blockFive (u, (1 : SL(1, k))) : Matrix (Fin 5) (Fin 5) k)
      (finSumFinEquiv (Sum.inr (0 : Fin 1)))
      (finSumFinEquiv (Sum.inr (0 : Fin 1))) = 1 := by
    change (MatrixNormCarrier.block (u, (1 : SL(1, k)))).val
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr (0 : Fin 1))))
      (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr (0 : Fin 1)))) = 1
    simp only [Equiv.symm_apply_apply]
    rfl
  have hc' : c = 1 := by
    rw [hlast] at hc
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using hc.symm
  refine ⟨hc', ?_⟩
  have hb : blockFive (u, (1 : SL(1, k))) = 1 := by
    apply Subtype.ext
    simpa [hc'] using h
  have he : (u, (1 : SL(1, k))) = 1 := blockFive_injective
    (by simpa only [map_one] using hb)
  exact congrArg Prod.fst he

end Feit.E8FifthBlockMatricesR37
