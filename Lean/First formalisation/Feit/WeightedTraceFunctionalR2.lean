import Feit.WeightedMatrixFiltrationR2

/-! The actual trace functional on a weighted matrix filtration. A homogeneous
covector annihilates all strictly higher opposite degrees. Its nonzeroness
constructs every scalar value using an actual opposite matrix unit, so no
surjectivity or nontrivial-character conclusion is assumed. -/

noncomputable section
namespace Feit.WeightedTraceFunctionalR2
open MatrixWeightTracePairingR2 WeightedMatrixFiltrationR2

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

def traceAgainst (D : Matrix n n K) : Matrix n n K →ₗ[K] K where
  toFun X := Matrix.trace (D * X)
  map_add' X Y := by simp [mul_add]
  map_smul' c X := by simp

@[simp] theorem traceAgainst_apply (D X : Matrix n n K) :
    traceAgainst D X = Matrix.trace (D * X) := rfl

omit [DecidableEq n] in
theorem trace_eq_zero_of_positive_filtration (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (X : Matrix n n K) (hX : X ∈ filtration K w a) : Matrix.trace X = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  exact hX i i (by simpa only [sub_self] using ha)

theorem traceAgainst_eq_zero_of_filtration (w : n → ℤ) (d a : ℤ)
    (ha : 0 < d + a) (D X : Matrix n n K)
    (hD : D ∈ grade K w d) (hX : X ∈ filtration K w a) : traceAgainst D X = 0 :=
  trace_eq_zero_of_positive_filtration w (d + a) ha (D * X)
    (mul_mem_filtration w d a D X (grade_le_filtration w d d le_rfl hD) hX)

theorem traceAgainst_eq_of_sub_mem (w : n → ℤ) (d a : ℤ)
    (ha : 0 < d + a) (D X Y : Matrix n n K)
    (hD : D ∈ grade K w d) (hXY : X - Y ∈ filtration K w a) :
    traceAgainst D X = traceAgainst D Y := by
  have h := traceAgainst_eq_zero_of_filtration w d a ha D (X - Y) hD hXY
  rw [map_sub] at h
  exact sub_eq_zero.mp h

/-- Opposite matrix units give every value on the actual opposite grade. -/
theorem exists_grade_trace_eq (w : n → ℤ) (d : ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w d) (hD0 : D ≠ 0) (c : K) :
    ∃ X ∈ grade K w (-d), traceAgainst D X = c := by
  classical
  have hentry : ∃ i j, D i j ≠ 0 := by
    by_contra h
    push Not at h
    apply hD0
    ext i j
    exact h i j
  obtain ⟨i, j, hij⟩ := hentry
  have hw : w i - w j = d := by
    by_contra h
    exact hij (hD i j h)
  refine ⟨Matrix.single j i (c / D i j), ?_, ?_⟩
  · have hw' : w j - w i = -d := by omega
    rw [← hw']
    exact single_mem_grade w j i (c / D i j)
  · simp only [traceAgainst_apply, Matrix.trace_mul_single,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    exact mul_div_cancel₀ c hij

def gradeFunctional (w : n → ℤ) (d : ℤ) (D : Matrix n n K) :
    grade K w (-d) →ₗ[K] K := (traceAgainst D).comp (grade K w (-d)).subtype

@[simp] theorem gradeFunctional_apply (w : n → ℤ) (d : ℤ)
    (D : Matrix n n K) (X : grade K w (-d)) :
    gradeFunctional w d D X = Matrix.trace (D * X.val) := rfl

theorem gradeFunctional_surjective (w : n → ℤ) (d : ℤ) (D : Matrix n n K)
    (hD : D ∈ grade K w d) (hD0 : D ≠ 0) :
    Function.Surjective (gradeFunctional w d D) := by
  intro c
  obtain ⟨X, hX, h⟩ := exists_grade_trace_eq w d D hD hD0 c
  exact ⟨⟨X, hX⟩, h⟩

theorem exists_filtration_trace_eq (w : n → ℤ) (d a : ℤ) (ha : a ≤ -d)
    (D : Matrix n n K) (hD : D ∈ grade K w d) (hD0 : D ≠ 0) (c : K) :
    ∃ X ∈ filtration K w a, traceAgainst D X = c := by
  obtain ⟨X, hX, h⟩ := exists_grade_trace_eq w d D hD hD0 c
  exact ⟨X, grade_le_filtration w a (-d) ha hX, h⟩

end Feit.WeightedTraceFunctionalR2
