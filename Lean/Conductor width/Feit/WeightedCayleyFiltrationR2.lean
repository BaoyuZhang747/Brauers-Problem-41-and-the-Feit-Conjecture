import Feit.CayleyIdealLeadingTermR2
import Feit.WeightedUnipotentSubgroupsR2
import Feit.WeightedMatrixComponentsR2

/-! The actual Cayley maps preserve the positive matrix-weight filtration
and have leading coefficient one. This uses filtered multiplication and the
constructed geometric inverse; no two-sided ideal of the full matrix ring
is introduced. -/

noncomputable section
namespace Feit.AllCharacteristicCayleyR2

open WeightedMatrixFiltrationR2 WeightedUnipotentSubgroupsR2

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

theorem inverse_one_add_mem_zero_filtration (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (x : Matrix n n K) (hx : x ∈ filtration K w a) :
    Ring.inverse (1 + x) ∈ filtration K w 0 := by
  have he := filtration_antitone w ha.le (inverse_one_add_sub_one_mem w a ha x hx)
  have hsum := Submodule.add_mem (filtration K w 0) (one_mem_zero_filtration w) he
  have heq : 1 + (Ring.inverse (1 + x) - 1) = Ring.inverse (1 + x) := by abel
  rwa [heq] at hsum

/-- The exact quadratic fraction error lies in degree at least twice a. -/
theorem fraction_sub_self_mem_filtration (δ : K) (w : n → ℤ) (a : ℤ) (ha : 0 < a)
    (x : Matrix n n K) (hx : x ∈ filtration K w a) :
    fraction δ x - x ∈ filtration K w (2 * a) := by
  rw [fraction_sub_self δ x (isNilpotent_of_positive_filtration w a ha x hx)]
  have hsquare : x * x ∈ filtration K w (2 * a) := by
    simpa only [two_mul] using mul_mem_filtration w a a x x hx hx
  have hleft : -(δ • (x * x)) ∈ filtration K w (2 * a) :=
    Submodule.neg_mem _ (Submodule.smul_mem _ δ hsquare)
  have hright := inverse_one_add_mem_zero_filtration w a ha (δ • x)
    (Submodule.smul_mem _ δ hx)
  simpa only [add_zero] using mul_mem_filtration w (2 * a) 0 _ _ hleft hright

theorem cayley_one_add_sub_mem_filtration (δ ε : K) (hsum : δ + ε = 1)
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) (x : Matrix n n K)
    (hx : x ∈ filtration K w a) :
    cayley δ ε (1 + x) - x ∈ filtration K w (2 * a) := by
  rw [cayley_eq_fraction δ ε hsum, add_sub_cancel_left]
  exact fraction_sub_self_mem_filtration δ w a ha x hx

theorem cayley_one_add_mem_filtration (δ ε : K) (hsum : δ + ε = 1)
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) (x : Matrix n n K)
    (hx : x ∈ filtration K w a) : cayley δ ε (1 + x) ∈ filtration K w a := by
  have he := filtration_antitone w (by omega : a ≤ 2 * a)
    (cayley_one_add_sub_mem_filtration δ ε hsum w a ha x hx)
  simpa only [sub_add_cancel] using Submodule.add_mem (filtration K w a) he hx

theorem cayley_sub_mem_filtration (δ ε : K) (hsum : δ + ε = 1)
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) (u : Matrix n n K)
    (hu : u - 1 ∈ filtration K w a) :
    cayley δ ε u - (u - 1) ∈ filtration K w (2 * a) := by
  have heq : 1 + (u - 1) = u := by abel
  simpa only [heq] using cayley_one_add_sub_mem_filtration δ ε hsum w a ha (u - 1) hu

theorem cayley_mem_filtration (δ ε : K) (hsum : δ + ε = 1)
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) (u : Matrix n n K)
    (hu : u - 1 ∈ filtration K w a) : cayley δ ε u ∈ filtration K w a := by
  have heq : 1 + (u - 1) = u := by abel
  simpa only [heq] using cayley_one_add_mem_filtration δ ε hsum w a ha (u - 1) hu

/-- The inverse Cayley formula has the same leading coordinate, all characteristics. -/
theorem uncayley_sub_one_sub_mem_filtration (δ ε : K) (hsum : δ + ε = 1)
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) (x : Matrix n n K)
    (hx : x ∈ filtration K w a) :
    uncayley δ ε x - 1 - x ∈ filtration K w (2 * a) := by
  rw [uncayley_eq_one_add_fraction δ ε hsum x
    (isNilpotent_of_positive_filtration w a ha x hx), add_sub_cancel_left]
  exact fraction_sub_self_mem_filtration (-δ) w a ha x hx

theorem uncayley_sub_one_mem_filtration (δ ε : K) (hsum : δ + ε = 1)
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) (x : Matrix n n K)
    (hx : x ∈ filtration K w a) : uncayley δ ε x - 1 ∈ filtration K w a := by
  have he := filtration_antitone w (by omega : a ≤ 2 * a)
    (uncayley_sub_one_sub_mem_filtration δ ε hsum w a ha x hx)
  simpa only [sub_add_cancel] using Submodule.add_mem (filtration K w a) he hx

theorem component_cayley_one_add (δ ε : K) (hsum : δ + ε = 1)
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) (x : Matrix n n K)
    (hx : x ∈ filtration K w a) :
    component K w a (cayley δ ε (1 + x)) = component K w a x := by
  have hz := component_zero_of_mem_next K w a _
    (filtration_antitone w (by omega : a + 1 ≤ 2 * a)
      (cayley_one_add_sub_mem_filtration δ ε hsum w a ha x hx))
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

theorem component_uncayley_sub_one (δ ε : K) (hsum : δ + ε = 1)
    (w : n → ℤ) (a : ℤ) (ha : 0 < a) (x : Matrix n n K)
    (hx : x ∈ filtration K w a) :
    component K w a (uncayley δ ε x - 1) = component K w a x := by
  have hz := component_zero_of_mem_next K w a _
    (filtration_antitone w (by omega : a + 1 ≤ 2 * a)
      (uncayley_sub_one_sub_mem_filtration δ ε hsum w a ha x hx))
  rw [map_sub] at hz
  exact sub_eq_zero.mp hz

end Feit.AllCharacteristicCayleyR2
