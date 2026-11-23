import Feit.E7MixedOriginalIndexR49
import Mathlib.Data.Nat.Factorization.Defs

/-! The faithful order-six prime cyclic group's exact order divides p^2-1.
The previously checked mixed index is a multiple of this smaller index;
only the native two-primary divisibility is used here. No finite-field or
root-system background is reproved. -/
namespace Feit.E7OrderSixOriginalPrimeIndexR50
open E7MixedOriginalIndexR49

theorem index_dvd_mixed_index (p r : ℕ) (hr : r=(p-1).factorization 2) :
    Nat.lcm 12 (2^(r+1)) ∣ index p := by
  apply Nat.lcm_dvd
  · exact (by decide : 12∣24).trans (twenty_four_dvd p)
  · have htwo : 2^(r+1)∣2*(p-1) := by
      subst r
      simpa only [pow_succ,Nat.mul_comm] using
        Nat.mul_dvd_mul_left 2 (Nat.ordProj_dvd (p-1) 2)
    exact htwo.trans (eta_period_dvd p)

theorem original_prime_order_dvd (p r : ℕ) (hr : r=(p-1).factorization 2)
    (hres : p%12=5 ∨ p%12=7) : Nat.lcm 12 (2^(r+1))∣p^2-1 :=
  (index_dvd_mixed_index p r hr).trans (index_dvd_quadratic p hres)

set_option pp.maxSteps 20000 in
#check index_dvd_mixed_index
set_option pp.maxSteps 20000 in
#check original_prime_order_dvd
end Feit.E7OrderSixOriginalPrimeIndexR50
