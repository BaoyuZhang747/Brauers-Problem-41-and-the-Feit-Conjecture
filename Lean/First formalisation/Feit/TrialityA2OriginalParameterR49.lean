import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Literal T4 parameter arithmetic, in both rational torus forms and all
characteristics. The original torus period and q-power class alternative
give order three; characteristic two is not assumed. The final series lemma
uses only the same parameter and its inverse, never a replacement label. -/
set_option Elab.async false
namespace Feit.TrialityA2OriginalParameterR49

theorem original_parameter_order_three
    {T : Type*} [Group T] (q sign : ℤ) (hsign : sign=1 ∨ sign=-1)
    (t : T) (hne : t≠1) (hperiod : t^(q^2+sign*q+1)=1)
    (hclass : t^q=t ∨ t^q=t⁻¹) :
    orderOf t=3 ∧ t^q=t^sign := by
  have hq2 : t^(q^2)=t := by
    rw [pow_two,zpow_mul]
    rcases hclass with h | h
    · rw [h,h]
    · rw [h,inv_zpow,h,inv_inv]
  have hcube : t^3=1 := by
    rcases hsign with rfl | rfl
    · rcases hclass with h | h
      · calc
          t^3=t*t*t := by simp only [pow_succ,pow_zero,one_mul]
          _=1 := by simpa only [one_mul,zpow_add,zpow_one,hq2,h] using hperiod
      · have ht : t=1 := by
          simpa only [one_mul,zpow_add,zpow_one,hq2,h,mul_inv_cancel,one_mul] using hperiod
        exact (hne ht).elim
    · rcases hclass with h | h
      · have ht : t=1 := by
          simpa only [neg_one_mul,zpow_add,zpow_neg,zpow_one,hq2,h,mul_inv_cancel,one_mul] using hperiod
        exact (hne ht).elim
      · calc
          t^3=t*t*t := by simp only [pow_succ,pow_zero,one_mul]
          _=1 := by simpa only [neg_one_mul,zpow_add,zpow_neg,zpow_one,hq2,h,inv_inv] using hperiod
  have hpower : t^q=t^sign := by
    rcases hsign with rfl | rfl
    · rcases hclass with h | h
      · simpa only [zpow_one] using h
      · have ht : t=1 := by
          simpa only [one_mul,zpow_add,zpow_one,hq2,h,mul_inv_cancel,one_mul] using hperiod
        exact (hne ht).elim
    · rcases hclass with h | h
      · have ht : t=1 := by
          simpa only [neg_one_mul,zpow_add,zpow_neg,zpow_one,hq2,h,mul_inv_cancel,one_mul] using hperiod
        exact (hne ht).elim
      · simpa only [zpow_neg_one] using h
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨orderOf_eq_prime hcube hne,hpower⟩

theorem unit_power_alternative
    {T : Type*} [Group T] (t : T) (horder : orderOf t=3)
    (n : ℕ) (hcoprime : n.Coprime 3) : t^n=t ∨ t^n=t⁻¹ := by
  have h3 : t^3=1 := by rw [← horder]; exact pow_orderOf_eq_one t
  have h2 : t^2=t⁻¹ := eq_inv_of_mul_eq_one_left ((pow_succ t 2).symm.trans h3)
  have hc : (n%3).Coprime 3 := by
    change Nat.gcd (n%3) 3=1
    rw [← Nat.gcd_rec,Nat.gcd_comm]
    exact hcoprime
  have hlt : n%3<3 := Nat.mod_lt n (by decide)
  have hp := pow_mod_orderOf t n
  rw [horder] at hp
  interval_cases hmod : n%3
  · norm_num [hmod] at hc
  · exact Or.inl (by simpa only [hmod,pow_one] using hp.symm)
  · exact Or.inr ((by simpa only [hmod] using hp.symm : t^n=t^2).trans h2)

theorem original_power_series
    {T X : Type*} [Group T] (series : T → Set X) (t : T)
    (horder : orderOf t=3) (hinverse : series t⁻¹=series t)
    (n : ℕ) (hcoprime : n.Coprime 3) (x : X) (hx : x∈series (t^n)) :
    x∈series t := by
  rcases unit_power_alternative t horder n hcoprime with h | h
  · simpa only [h] using hx
  · simpa only [h,hinverse] using hx

#check original_parameter_order_three
#check unit_power_alternative
#check original_power_series
end Feit.TrialityA2OriginalParameterR49
