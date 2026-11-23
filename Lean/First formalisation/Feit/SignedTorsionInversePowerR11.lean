import Feit.SignedPrimeTorusDenominatorR8
import Mathlib.Data.Int.GCD

/-! Integral inverse exponents for each signed prime-power step on the
same h-torsion subgroup. The sign may differ at the closing step. No
Frobenius inverse on arbitrary scheme points is asserted. -/
noncomputable section
namespace Feit.SignedTorsionInversePowerR11
open SignedPrimeTorusDenominatorR8

variable {G : Type*} [Group G]

/-- Bezout supplies one integer inverse exponent valid for every power of xi. -/
theorem inverse_power (p k h : ℕ) (b : Bool) (hcop : h.Coprime p)
    (xi : G) (hxi : xi ^ (h : ℤ) = 1) :
    ∃ z : ℤ, ∀ a : ℤ, (xi ^ (z*a)) ^ (signedPrimePower p k b) = xi ^ a := by
  let z : ℤ := if b then -Nat.gcdA (p^k) h else Nat.gcdA (p^k) h
  let t : ℤ := Nat.gcdB (p^k) h
  have hcop' : (p^k).Coprime h := (hcop.pow_right k).symm
  have hbez : (1 : ℤ) = ((p^k : ℕ) : ℤ)*Nat.gcdA (p^k) h +
      (h : ℤ)*Nat.gcdB (p^k) h := by
    simpa only [hcop'.gcd_eq_one, Nat.cast_one] using Nat.gcd_eq_gcd_ab (p^k) h
  have hz : signedPrimePower p k b*z + (h : ℤ)*t = 1 := by
    cases b <;> simpa [z,t,signedPrimePower] using hbez.symm
  refine ⟨z,?_⟩
  intro a
  have hh : xi ^ ((h : ℤ)*(t*a)) = 1 := by
    rw [zpow_mul,hxi,one_zpow]
  calc
    (xi ^ (z*a)) ^ (signedPrimePower p k b) =
        xi ^ (a*(signedPrimePower p k b*z)) := by
      rw [←zpow_mul]
      congr 1
      ring
    _ = xi ^ (a*(signedPrimePower p k b*z)+(h : ℤ)*(t*a)) := by
      rw [zpow_add,hh,mul_one]
    _ = xi ^ a := by
      rw [show a*(signedPrimePower p k b*z)+(h : ℤ)*(t*a) =
        (signedPrimePower p k b*z+(h : ℤ)*t)*a by ring,hz,one_mul]

end Feit.SignedTorsionInversePowerR11
