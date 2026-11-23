import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel

/-! The literal matrix trace pairs opposite weight grades perfectly, in every
characteristic. Homogeneous spaces are concrete matrix submodules; opposite
matrix units prove separation, and transposition supplies equal dimensions.
This is the matrix-grading component of `uniform_staircases.tex:88--89`.
Rational unitary descent and the centered-string commutator calculation are
separate obligations. -/

noncomputable section
namespace Feit.MatrixWeightTracePairingR2

variable (K : Type*) {n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Degree `d` consists of matrices supported on the actual weight difference
`w i - w j = d`. -/
def grade (w : n → ℤ) (d : ℤ) : Submodule K (Matrix n n K) where
  carrier := {x | ∀ i j, w i - w j ≠ d → x i j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i j hij
    simp only [Matrix.add_apply, hx i j hij, hy i j hij, add_zero]
  smul_mem' := by
    intro a x hx i j hij
    simp only [Matrix.smul_apply, hx i j hij, smul_zero]

variable {K}

omit [Fintype n] [DecidableEq n] in
@[simp] theorem mem_grade (w : n → ℤ) (d : ℤ) (x : Matrix n n K) :
    x ∈ grade K w d ↔ ∀ i j, w i - w j ≠ d → x i j = 0 := Iff.rfl

omit [Fintype n] in
theorem single_mem_grade (w : n → ℤ) (i j : n) (a : K) :
    Matrix.single i j a ∈ grade K w (w i - w j) := by
  intro r s hrs
  apply Matrix.single_apply_of_ne
  rintro ⟨rfl, rfl⟩
  exact hrs rfl

omit [DecidableEq n] in
theorem mul_mem_grade (w : n → ℤ) (d e : ℤ) (x y : Matrix n n K)
    (hx : x ∈ grade K w d) (hy : y ∈ grade K w e) :
    x * y ∈ grade K w (d + e) := by
  intro i k hik
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : w i - w j = d
  · have hjk : w j - w k ≠ e := by
      intro hjk
      apply hik
      rw [← hij, ← hjk]
      abel
    simp only [hy j k hjk, mul_zero]
  · simp only [hx i j hij, zero_mul]

omit [DecidableEq n] in
/-- Every nonzero grade is literally contained in the traceless matrices. -/
theorem trace_eq_zero_of_nonzero_grade (w : n → ℤ) (d : ℤ) (hd : d ≠ 0)
    (x : Matrix n n K) (hx : x ∈ grade K w d) : Matrix.trace x = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact hx i i (by simpa only [sub_self, ne_eq, eq_comm] using hd)

omit [DecidableEq n] in
theorem trace_mul_eq_zero_of_grades (w : n → ℤ) (d e : ℤ) (hde : d + e ≠ 0)
    (x y : Matrix n n K) (hx : x ∈ grade K w d) (hy : y ∈ grade K w e) :
    Matrix.trace (x * y) = 0 :=
  trace_eq_zero_of_nonzero_grade w (d + e) hde (x * y) (mul_mem_grade w d e x y hx hy)

omit [Fintype n] [DecidableEq n] in
theorem transpose_mem_grade (w : n → ℤ) (d : ℤ) (x : Matrix n n K)
    (hx : x ∈ grade K w d) : x.transpose ∈ grade K w (-d) := by
  intro i j hij
  apply hx j i
  intro hji
  apply hij
  rw [← hji, neg_sub]

variable (K)

/-- Transposition is an actual linear equivalence between opposite grades. -/
def transposeEquiv (w : n → ℤ) (d : ℤ) : grade K w d ≃ₗ[K] grade K w (-d) where
  toFun x := ⟨x.val.transpose, transpose_mem_grade w d x.val x.property⟩
  invFun y := ⟨y.val.transpose, by
    simpa only [neg_neg] using transpose_mem_grade w (-d) y.val y.property⟩
  left_inv x := Subtype.ext (Matrix.transpose_transpose x.val)
  right_inv y := Subtype.ext (Matrix.transpose_transpose y.val)
  map_add' x y := Subtype.ext (Matrix.transpose_add x.val y.val)
  map_smul' a x := Subtype.ext (Matrix.transpose_smul a x.val)

/-- The pairing is the full matrix trace, with no extra field trace. -/
def oppositePairing (w : n → ℤ) (d : ℤ) :
    grade K w d →ₗ[K] grade K w (-d) →ₗ[K] K where
  toFun x :=
    { toFun := fun y => Matrix.trace (x.val * y.val)
      map_add' := by intro y z; simp [mul_add]
      map_smul' := by intro a y; simp }
  map_add' := by intro x y; ext z; simp [add_mul]
  map_smul' := by intro a x; ext y; simp

@[simp] theorem oppositePairing_apply (w : n → ℤ) (d : ℤ)
    (x : grade K w d) (y : grade K w (-d)) :
    oppositePairing K w d x y = Matrix.trace (x.val * y.val) := rfl

variable {K}

/-- Opposite matrix units detect every nonzero homogeneous matrix. -/
theorem eq_zero_of_trace_mul_opposite (w : n → ℤ) (d : ℤ) (x : Matrix n n K)
    (hx : x ∈ grade K w d)
    (htrace : ∀ y ∈ grade K w (-d), Matrix.trace (x * y) = 0) : x = 0 := by
  ext i j
  by_cases hij : w i - w j = d
  · have hsingle : Matrix.single j i (1 : K) ∈ grade K w (-d) := by
      rw [← hij, neg_sub]
      exact single_mem_grade w j i 1
    simpa only [Matrix.trace_mul_single, MulOpposite.op_one, one_smul, Matrix.zero_apply]
      using htrace (Matrix.single j i 1) hsingle
  · exact hx i j hij

theorem eq_zero_of_opposite_mul_trace (w : n → ℤ) (d : ℤ) (y : Matrix n n K)
    (hy : y ∈ grade K w (-d))
    (htrace : ∀ x ∈ grade K w d, Matrix.trace (x * y) = 0) : y = 0 := by
  apply eq_zero_of_trace_mul_opposite w (-d) y hy
  intro x hx
  rw [Matrix.trace_mul_comm]
  exact htrace x (by simpa only [neg_neg] using hx)

variable (K)

theorem oppositePairing_injective (w : n → ℤ) (d : ℤ) :
    Function.Injective (oppositePairing K w d) := by
  intro x y h
  apply Subtype.ext
  ext i j
  by_cases hij : w i - w j = d
  · have hsingle : Matrix.single j i (1 : K) ∈ grade K w (-d) := by
      rw [← hij, neg_sub]
      exact single_mem_grade w j i 1
    have heq := LinearMap.congr_fun h ⟨Matrix.single j i 1, hsingle⟩
    simpa only [oppositePairing_apply, Matrix.trace_mul_single,
      MulOpposite.op_one, one_smul] using heq
  · rw [x.property i j hij, y.property i j hij]

theorem oppositePairing_bijective (w : n → ℤ) (d : ℤ) :
    Function.Bijective (oppositePairing K w d) := by
  have hdim : Module.finrank K (grade K w d) =
      Module.finrank K (Module.Dual K (grade K w (-d))) := by
    rw [Subspace.dual_finrank_eq]
    exact (transposeEquiv K w d).finrank_eq
  exact ⟨oppositePairing_injective K w d,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
      (oppositePairing_injective K w d)⟩

/-- Perfect duality is constructed from actual matrix-unit separation.
No nondegeneracy premise or restriction on the characteristic occurs. -/
def traceDualEquiv (w : n → ℤ) (d : ℤ) :
    grade K w d ≃ₗ[K] Module.Dual K (grade K w (-d)) :=
  LinearEquiv.ofBijective (oppositePairing K w d) (oppositePairing_bijective K w d)

@[simp] theorem traceDualEquiv_apply (w : n → ℤ) (d : ℤ)
    (x : grade K w d) (y : grade K w (-d)) :
    traceDualEquiv K w d x y = Matrix.trace (x.val * y.val) := rfl

end Feit.MatrixWeightTracePairingR2
