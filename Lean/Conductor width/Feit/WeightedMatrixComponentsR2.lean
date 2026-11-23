import Feit.WeightedMatrixFiltrationR2

/-! Literal homogeneous entry projections for the weighted matrix filtration.
The degree-a component splits F_a modulo F_(a+1); neither the component nor
the next filtration piece is assumed to be an ideal of the full algebra. -/

noncomputable section
namespace Feit.WeightedMatrixFiltrationR2

open MatrixWeightTracePairingR2

variable (K : Type*) {n : Type*} [Field K]

/-- Extract precisely those entries whose actual weight difference is `a`. -/
def component (w : n → ℤ) (a : ℤ) : Matrix n n K →ₗ[K] grade K w a where
  toFun x := ⟨fun i j => if w i - w j = a then x i j else 0, by
    intro i j hij
    simp only [if_neg hij]⟩
  map_add' x y := by
    apply Subtype.ext
    ext i j
    change (if w i - w j = a then x i j + y i j else 0) =
      (if w i - w j = a then x i j else 0) + (if w i - w j = a then y i j else 0)
    split_ifs <;> simp
  map_smul' c x := by
    apply Subtype.ext
    ext i j
    change (if w i - w j = a then c * x i j else 0) =
      c * (if w i - w j = a then x i j else 0)
    split_ifs <;> simp

@[simp] theorem component_apply (w : n → ℤ) (a : ℤ)
    (x : Matrix n n K) (i j : n) :
    (component K w a x).val i j = if w i - w j = a then x i j else 0 := rfl

theorem component_of_mem_grade (w : n → ℤ) (a : ℤ) (x : Matrix n n K)
    (hx : x ∈ grade K w a) : (component K w a x).val = x := by
  ext i j
  by_cases hij : w i - w j = a
  · simp [hij]
  · simp [hij, hx i j hij]

@[simp] theorem component_grade (w : n → ℤ) (a : ℤ) (x : grade K w a) :
    component K w a x.val = x := Subtype.ext (component_of_mem_grade K w a x.val x.property)

theorem component_zero_of_mem_next (w : n → ℤ) (a : ℤ) (x : Matrix n n K)
    (hx : x ∈ filtration K w (a + 1)) : component K w a x = 0 := by
  apply Subtype.ext
  ext i j
  by_cases hij : w i - w j = a
  · simp [hij, hx i j (by omega)]
  · simp [hij]

theorem sub_component_mem_next (w : n → ℤ) (a : ℤ) (x : Matrix n n K)
    (hx : x ∈ filtration K w a) :
    x - (component K w a x).val ∈ filtration K w (a + 1) := by
  intro i j hij
  by_cases heq : w i - w j = a
  · simp [heq]
  · simp [heq, hx i j (by omega)]

theorem component_eq_zero_iff_mem_next (w : n → ℤ) (a : ℤ) (x : Matrix n n K)
    (hx : x ∈ filtration K w a) :
    component K w a x = 0 ↔ x ∈ filtration K w (a + 1) := by
  constructor
  · intro h
    have he := sub_component_mem_next K w a x hx
    simpa only [h, Submodule.coe_zero, sub_zero] using he
  · exact component_zero_of_mem_next K w a x

end Feit.WeightedMatrixFiltrationR2
