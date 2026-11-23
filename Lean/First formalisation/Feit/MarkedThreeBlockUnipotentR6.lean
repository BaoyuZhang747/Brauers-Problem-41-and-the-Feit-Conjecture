import Feit.MarkedLinearParabolicProjectionR6

/-! Explicit three upper blocks of the actual marked linear radical.
These matrix units also serve as coordinates for the unitary subgroup. -/

noncomputable section
namespace Feit.MarkedThreeBlockUnipotentR6

open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6

variable (K : Type*) [Field K] (l v : ℕ)

def upperMatrix (X : Matrix (Fin l) (Fin v) K) (Y : Matrix (Fin v) (Fin l) K)
    (Z : Matrix (Fin l) (Fin l) K) : Matrix (Index l v) (Index l v) K
  | .inl i, .inl j => (1 : Matrix (Fin l) (Fin l) K) i j
  | .inl i, .inr (.inl j) => X i j
  | .inl i, .inr (.inr j) => Z i j
  | .inr (.inl _), .inl _ => 0
  | .inr (.inl i), .inr (.inl j) => (1 : Matrix (Fin v) (Fin v) K) i j
  | .inr (.inl i), .inr (.inr j) => Y i j
  | .inr (.inr _), .inl _ => 0
  | .inr (.inr _), .inr (.inl _) => 0
  | .inr (.inr i), .inr (.inr j) => (1 : Matrix (Fin l) (Fin l) K) i j

@[simp] theorem upperMatrix_zero : upperMatrix K l v 0 0 0 = 1 := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
    simp [upperMatrix, Matrix.one_apply]

theorem upperMatrix_mul (X X' : Matrix (Fin l) (Fin v) K)
    (Y Y' : Matrix (Fin v) (Fin l) K) (Z Z' : Matrix (Fin l) (Fin l) K) :
    upperMatrix K l v X Y Z * upperMatrix K l v X' Y' Z' =
      upperMatrix K l v (X + X') (Y + Y') (Z + Z' + X * Y') := by
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  all_goals simp [Matrix.mul_apply, Fintype.sum_sum_type, upperMatrix, Matrix.one_apply]
  all_goals ring

def upperUnit (X : Matrix (Fin l) (Fin v) K) (Y : Matrix (Fin v) (Fin l) K)
    (Z : Matrix (Fin l) (Fin l) K) : ambient K l v where
  val := upperMatrix K l v X Y Z
  inv := upperMatrix K l v (-X) (-Y) (X * Y - Z)
  val_inv := by
    rw [upperMatrix_mul]
    have hz : Z + (X * Y - Z) + X * -Y = 0 := by rw [Matrix.mul_neg]; abel
    rw [add_neg_cancel, add_neg_cancel, hz, upperMatrix_zero]
  inv_val := by
    rw [upperMatrix_mul]
    have hz : X * Y - Z + Z + -X * Y = 0 := by rw [Matrix.neg_mul]; abel
    rw [neg_add_cancel, neg_add_cancel, hz, upperMatrix_zero]

@[simp] theorem upperUnit_val (X : Matrix (Fin l) (Fin v) K) (Y : Matrix (Fin v) (Fin l) K)
    (Z : Matrix (Fin l) (Fin l) K) :
    (upperUnit K l v X Y Z).val = upperMatrix K l v X Y Z := rfl

@[simp] theorem upperUnit_inv (X : Matrix (Fin l) (Fin v) K) (Y : Matrix (Fin v) (Fin l) K)
    (Z : Matrix (Fin l) (Fin l) K) :
    (upperUnit K l v X Y Z).inv = upperMatrix K l v (-X) (-Y) (X * Y - Z) := rfl

theorem upperUnit_mem_radical (X : Matrix (Fin l) (Fin v) K) (Y : Matrix (Fin v) (Fin l) K)
    (Z : Matrix (Fin l) (Fin l) K) : upperUnit K l v X Y Z ∈ unipotentRadical K l v := by
  apply (mem_unipotentRadical_iff K l v _).mpr
  constructor
  · intro i j hij
    rcases i with i | (i | i) <;> rcases j with j | (j | j)
    all_goals simp [block] at hij
    all_goals rfl
  · ext i j
    rcases i with i | (i | i) <;> rcases j with j | (j | j) <;>
      simp [diagonalPart, upperUnit, upperMatrix, Matrix.one_apply]

theorem upperMatrix_mulVec_first (X : Matrix (Fin l) (Fin v) K)
    (Y : Matrix (Fin v) (Fin l) K) (Z : Matrix (Fin l) (Fin l) K)
    (x : Index l v → K) (i : Fin l) :
    (upperMatrix K l v X Y Z *ᵥ x) (.inl i) =
      x (.inl i) + ∑ j, X i j * x (.inr (.inl j)) + ∑ j, Z i j * x (.inr (.inr j)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, upperMatrix, Matrix.one_apply]
  ring

theorem upperMatrix_mulVec_middle (X : Matrix (Fin l) (Fin v) K)
    (Y : Matrix (Fin v) (Fin l) K) (Z : Matrix (Fin l) (Fin l) K)
    (x : Index l v → K) (i : Fin v) :
    (upperMatrix K l v X Y Z *ᵥ x) (.inr (.inl i)) =
      x (.inr (.inl i)) + ∑ j, Y i j * x (.inr (.inr j)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, upperMatrix, Matrix.one_apply]

theorem upperMatrix_mulVec_last (X : Matrix (Fin l) (Fin v) K)
    (Y : Matrix (Fin v) (Fin l) K) (Z : Matrix (Fin l) (Fin l) K)
    (x : Index l v → K) (i : Fin l) :
    (upperMatrix K l v X Y Z *ᵥ x) (.inr (.inr i)) = x (.inr (.inr i)) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, upperMatrix, Matrix.one_apply]

end Feit.MarkedThreeBlockUnipotentR6
