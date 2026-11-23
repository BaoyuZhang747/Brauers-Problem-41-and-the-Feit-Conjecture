import Feit.FiniteSchurOneBoxR6
import Feit.StaircaseYoungDiagramsR2

/-! Actual removable corners of a staircase and its literal one-letter
Jacobi--Trudi coefficient. The upper-right corner gives the existing source
residual. The expression contains each of the actual corners exactly once. -/

noncomputable section
open scoped BigOperators
namespace Feit.StaircaseOneBoxBranchingR6
open FiniteNewtonDeterminantR3 FiniteNewtonOneLetterR6 FiniteSchurOneBoxR6
open StaircaseYoungDiagramsR2

def cornerDeleted (a : ℕ) (t : Fin a) : YoungDiagram where
  cells := (staircase a).cells.filter (fun c => c ≠ (t.val, a-1-t.val))
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨x,y⟩ ⟨hxi,hyj⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, YoungDiagram.mem_cells,
      mem_staircase, ne_eq, Prod.mk.injEq] at h ⊢
    have ht := t.isLt
    constructor <;> omega

@[simp] theorem mem_cornerDeleted (a : ℕ) (t : Fin a) (i j : ℕ) :
    (i,j) ∈ cornerDeleted a t ↔ i+j<a ∧ (i,j) ≠ (t.val,a-1-t.val) := by
  change (i,j) ∈ (staircase a).cells.filter _ ↔ _
  simp only [Finset.mem_filter, YoungDiagram.mem_cells, mem_staircase]

theorem cornerDeleted_rowLen (a : ℕ) (t : Fin a) (i : ℕ) :
    (cornerDeleted a t).rowLen i = if i=t.val then a-i-1 else a-i := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_cornerDeleted]
  have ht := t.isLt
  simp only [ne_eq, Prod.mk.injEq]
  split_ifs <;> omega

theorem cornerDeleted_height_le (a : ℕ) (t : Fin a) :
    (cornerDeleted a t).colLen 0 ≤ a := by
  by_contra! h
  have hm := YoungDiagram.mem_iff_lt_colLen.mpr h
  rw [mem_cornerDeleted] at hm
  omega

theorem cornerDeleted_zero (a : ℕ) (ha : 0<a) :
    cornerDeleted a ⟨0,ha⟩ = residual a := by
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [mem_cornerDeleted, mem_residual, ne_eq, Prod.mk.injEq]
  omega

theorem cornerDeleted_injective (a : ℕ) : Function.Injective (cornerDeleted a) := by
  intro t u h
  by_contra hne
  have hval : t.val ≠ u.val := fun he => hne (Fin.ext he)
  have ht := t.isLt
  have hm : (t.val,a-1-t.val) ∈ cornerDeleted a u := by
    rw [mem_cornerDeleted]
    constructor
    · omega
    · intro he
      exact hval (Prod.mk.inj he).1
  rw [← h] at hm
  simp only [mem_cornerDeleted, ne_eq, not_true_eq_false, and_false] at hm

theorem cornerDeleted_sdiff (a : ℕ) (t : Fin a) :
    (staircase a).cells \ (cornerDeleted a t).cells = {(t.val,a-1-t.val)} := by
  ext ⟨i,j⟩
  have ht := t.isLt
  simp only [Finset.mem_sdiff, YoungDiagram.mem_cells, mem_staircase,
    mem_cornerDeleted, Finset.mem_singleton, ne_eq, Prod.mk.injEq]
  omega

theorem removed_cornerDeleted (a : ℕ) (t : Fin a) :
    removed (staircase a) (cornerDeleted a t) = 1 := by
  rw [removed, cornerDeleted_sdiff, Finset.card_singleton]

variable {A : Type*} [CommRing A] [Algebra ℚ A]

theorem determinant_trim_zero (P : ℕ → A) {r : ℕ} (μ : Fin (r+1) → ℕ)
    (hlast : μ (Fin.last r) = 0) :
    determinant P μ = determinant P (fun i : Fin r => μ i.castSucc) := by
  classical
  unfold determinant
  rw [Matrix.det_succ_row _ (Fin.last r), Finset.sum_eq_single (Fin.last r)]
  · have hm : (matrix P μ).submatrix (Fin.last r).succAbove
          (Fin.last r).succAbove =
        matrix P (fun i : Fin r => μ i.castSucc) := by
      ext i j
      simp [matrix]
    rw [hm]
    simp [matrix, hlast, signedComplete, pow_add, ← mul_pow]
  · intro j _ hj
    have hjlt : j.val < r := by
      have := j.isLt
      have : j.val ≠ r := fun he => hj (Fin.ext he)
      omega
    have hz : matrix P μ (Fin.last r) j = 0 := by
      unfold matrix
      rw [hlast]
      apply signedComplete_of_neg
      simp only [Nat.cast_zero, Fin.val_last]
      omega
    rw [hz, mul_zero, zero_mul]
  · simp

theorem determinant_padded_rows (P : ℕ → A) (μ : YoungDiagram) (r : ℕ)
    (hr : μ.colLen 0 ≤ r) :
    determinant P (fun i : Fin r => μ.rowLen i.val) = diagramExpression P μ := by
  unfold diagramExpression
  induction r with
  | zero =>
    have hz : μ.colLen 0 = 0 := by omega
    exact congrArg (fun k => determinant P (fun i : Fin k => μ.rowLen i.val)) hz.symm
  | succ r ih =>
    by_cases heq : μ.colLen 0 = r+1
    · exact congrArg (fun k => determinant P (fun i : Fin k => μ.rowLen i.val)) heq.symm
    · have hr' : μ.colLen 0 ≤ r := by omega
      have hz : μ.rowLen r = 0 := by
        by_contra! hn
        have hm : (r,0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have := YoungDiagram.mem_iff_lt_colLen.mp hm
        omega
      rw [determinant_trim_zero P _ (by simpa using hz)]
      exact ih hr'

theorem staircase_onebox (P : ℕ → A) (a : ℕ) :
    (diagramExpression (oneLetter P) (staircase a)).coeff 1 =
      ∑ t : Fin a, diagramExpression P (cornerDeleted a t) := by
  classical
  have hh : (staircase a).colLen 0 = a := by
    rw [← YoungDiagram.rowLen_transpose, staircase_transpose, staircase_rowLen]
    omega
  unfold diagramExpression
  rw [hh, determinant_onebox]
  · apply Finset.sum_congr rfl
    intro t _
    have hrows : Function.update (fun i : Fin a => (staircase a).rowLen i.val)
        t ((staircase a).rowLen t.val - 1) =
        fun i : Fin a => (cornerDeleted a t).rowLen i.val := by
      funext i
      by_cases hi : i=t
      · subst i
        simp [cornerDeleted_rowLen]
      · have hval : i.val ≠ t.val := by simpa only [Fin.ext_iff] using hi
        simp [Function.update_of_ne hi, cornerDeleted_rowLen, hval]
    rw [hrows]
    exact determinant_padded_rows P (cornerDeleted a t) a (cornerDeleted_height_le a t)
  · intro i
    rw [staircase_rowLen]
    omega

end Feit.StaircaseOneBoxBranchingR6
