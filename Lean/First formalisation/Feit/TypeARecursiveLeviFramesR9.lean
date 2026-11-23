import Feit.WeightCentralizerFrobeniusPowerR6
import Feit.MatrixSemilinearBaseChangeR8

/-! Recursive frames stay in the SAME equality-weight centralizer. The frames
remove each internal Levi residual of the selected semilinear arrow by forward
recursion. No Lang surjectivity or wrap identity is assumed or concluded. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeARecursiveLeviFramesR9
open Matrix GeneralLinearWeightCentralizerR6 MatrixPermutationConjugationR3
open WeightCentralizerFrobeniusPowerR6
variable (I L : Type*) [Fintype I] [DecidableEq I] [Field L]

/-- The existing field automorphism is the literal matrix-word endomorphism. -/
theorem ambient_eq_frobenius (e : Equiv.Perm I) (b : Bool) (f : L ≃+* L)
    (C : GeneralLinearGroup I L) :
    ambient I L e b f C = MatrixSemilinearBaseChangeR8.frobenius I L f.toRingHom b e C := by
  cases b
  · exact reindex_units_eq_conjugation L e (GeneralLinearGroup.map f.toRingHom C)
  · exact GeneralLinearCorrectedGraphR6.corrected_conjugation I L e
      (GeneralLinearGroup.map f.toRingHom C)

variable (w : I → ℤ) (e : Equiv.Perm I)
  (he : ∀ i j, w (e i)=w (e j) ↔ w i=w j)
  (b : Bool) (f : L ≃+* L) (R : centralizer I w L)

/-- Forward recursive corrections, as actual elements of the same Levi. -/
def frame : ℕ → centralizer I w L
  | 0 => 1
  | n+1 => R * action I L w e he b f (frame n)

@[simp] theorem frame_zero : frame I L w e he b f R 0 = 1 := rfl

@[simp] theorem frame_succ (n : ℕ) :
    frame I L w e he b f R (n+1) =
      R * action I L w e he b f (frame I L w e he b f R n) := rfl

theorem frame_mem (n : ℕ) :
    (frame I L w e he b f R n).val ∈ centralizer I w L :=
  (frame I L w e he b f R n).property

/-- Each internal adjusted residual is literally the identity matrix. -/
theorem internal_residual (n : ℕ) :
    (frame I L w e he b f R (n+1)).val⁻¹ * R.val *
      MatrixSemilinearBaseChangeR8.frobenius I L f.toRingHom b e
        (frame I L w e he b f R n).val = 1 := by
  rw [← ambient_eq_frobenius]
  change (R.val * ambient I L e b f (frame I L w e he b f R n).val)⁻¹ *
    R.val * ambient I L e b f (frame I L w e he b f R n).val = 1
  group

variable (C0 Y : GeneralLinearGroup I L)
  (hC0 : C0⁻¹ * Y * MatrixSemilinearBaseChangeR8.word I L f.toRingHom b C0 =
    R.val * permutationUnit L e)

/-- The original frame is corrected only inside its original Levi. -/
def chartFrame (n : ℕ) : GeneralLinearGroup I L :=
  C0 * (frame I L w e he b f R n).val

@[simp] theorem chartFrame_zero : chartFrame I L w e he b f R C0 0 = C0 := by
  simp [chartFrame, frame]

include hC0 in
/-- The actual selected arrow carries adjacent charts with the SAME permutation. -/
theorem chartFrame_step (n : ℕ) :
    Y * MatrixSemilinearBaseChangeR8.word I L f.toRingHom b
      (chartFrame I L w e he b f R C0 n) =
      chartFrame I L w e he b f R C0 (n+1) * permutationUnit L e := by
  have hbase : Y * MatrixSemilinearBaseChangeR8.word I L f.toRingHom b C0 =
      C0 * (R.val * permutationUnit L e) := by
    rw [← hC0]
    group
  have hnext : (frame I L w e he b f R (n+1)).val =
      R.val * (permutationUnit L e *
        MatrixSemilinearBaseChangeR8.word I L f.toRingHom b
          (frame I L w e he b f R n).val * (permutationUnit L e)⁻¹) := by
    change R.val * ambient I L e b f _ = _
    rw [ambient_eq_frobenius]
    rfl
  rw [chartFrame, map_mul, ← mul_assoc, hbase, chartFrame, hnext]
  group

include hC0 in
/-- The original unpermuted word has exactly this monomial residual. -/
theorem chartFrame_residual (n : ℕ) :
    (chartFrame I L w e he b f R C0 (n+1))⁻¹ * Y *
      MatrixSemilinearBaseChangeR8.word I L f.toRingHom b
        (chartFrame I L w e he b f R C0 n) = permutationUnit L e := by
  rw [mul_assoc, chartFrame_step I L w e he b f R C0 Y hC0]
  group

end Feit.TypeARecursiveLeviFramesR9
