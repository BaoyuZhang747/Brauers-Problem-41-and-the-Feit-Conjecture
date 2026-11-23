import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.GroupTheory.OrderOfElement

/-! A constructed coefficient extension with a unit separating all integer
exponents. The variable is transcendental, including over finite fields;
no infinite-order unit or field-size premise is supplied. -/
noncomputable section
namespace Feit.RationalFunctionSeparatingUnitR23

variable (k : Type*) [Field k]

def coefficient : k →+* RatFunc k := RatFunc.C

theorem coefficient_injective : Function.Injective (coefficient k) :=
  RatFunc.C_injective

def variableUnit : (RatFunc k)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

theorem variableUnit_val : (variableUnit k).val = RatFunc.X := rfl

theorem variableUnit_not_isOfFinOrder : ¬ IsOfFinOrder (variableUnit k) := by
  intro h
  obtain ⟨n, hn, he⟩ := h.exists_pow_eq_one
  have hv := congrArg Units.val he
  have hx : (RatFunc.X : RatFunc k) ^ n = 1 := by
    simpa only [Units.val_pow_eq_pow_val, variableUnit_val, Units.val_one] using hv
  have ht : Transcendental k ((RatFunc.X : RatFunc k) ^ n) :=
    RatFunc.transcendental_X.pow hn
  rw [hx] at ht
  exact ht isAlgebraic_one

theorem variableUnit_zpow_injective :
    Function.Injective (fun n : ℤ => variableUnit k ^ n) :=
  injective_zpow_iff_not_isOfFinOrder.mpr (variableUnit_not_isOfFinOrder k)

theorem variableUnit_val_zpow_injective :
    Function.Injective (fun n : ℤ => (variableUnit k ^ n).val) := by
  intro a b he
  exact variableUnit_zpow_injective k (Units.ext he)

end Feit.RationalFunctionSeparatingUnitR23
