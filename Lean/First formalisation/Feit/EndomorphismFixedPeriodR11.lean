import Feit.CyclicActionOfPeriod

/-! Restrict an endomorphism to the fixed subgroup of its positive iterate.
The restriction is an actual automorphism; no ambient inverse is assumed. -/
noncomputable section
namespace Feit.EndomorphismFixedPeriodR11

variable {X : Type*} [Group X] (sigma : X →* X) (r : ℕ)

def fixed : Subgroup X where
  carrier := {x | sigma^[r] x = x}
  one_mem' := iterate_map_one sigma r
  mul_mem' := by
    intro x y hx hy
    change sigma^[r] x = x at hx
    change sigma^[r] y = y at hy
    change sigma^[r] (x * y) = x * y
    rw [iterate_map_mul, hx, hy]
  inv_mem' := by
    intro x hx
    change sigma^[r] x = x at hx
    change sigma^[r] x⁻¹ = x⁻¹
    rw [iterate_map_inv, hx]

@[simp] theorem mem_fixed (x : X) : x ∈ fixed sigma r ↔ sigma^[r] x = x := Iff.rfl

def restriction : fixed sigma r →* fixed sigma r where
  toFun x := ⟨sigma x.val, by
    change sigma^[r] (sigma x.val) = sigma x.val
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
    exact congrArg sigma x.property⟩
  map_one' := Subtype.ext (map_one sigma)
  map_mul' x y := Subtype.ext (map_mul sigma x.val y.val)

@[simp] theorem restriction_val (x : fixed sigma r) :
    (restriction sigma r x).val = sigma x.val := rfl

theorem restriction_iterate (k : ℕ) (x : fixed sigma r) :
    ((restriction sigma r)^[k] x).val = sigma^[k] x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', restriction_val, ih,
      Function.iterate_succ_apply']

theorem restriction_period (x : fixed sigma r) :
    (restriction sigma r)^[r] x = x := by
  apply Subtype.ext
  exact (restriction_iterate sigma r r x).trans x.property

def automorphism (hr : 0 < r) : MulAut (fixed sigma r) :=
  CyclicActionOfPeriod.automorphism (restriction sigma r) r hr
    (restriction_period sigma r)

@[simp] theorem automorphism_val (hr : 0 < r) (x : fixed sigma r) :
    (automorphism sigma r hr x).val = sigma x.val := rfl

theorem automorphism_power (hr : 0 < r) : automorphism sigma r hr ^ r = 1 :=
  CyclicActionOfPeriod.automorphism_power (restriction sigma r) r hr
    (restriction_period sigma r)

end Feit.EndomorphismFixedPeriodR11
