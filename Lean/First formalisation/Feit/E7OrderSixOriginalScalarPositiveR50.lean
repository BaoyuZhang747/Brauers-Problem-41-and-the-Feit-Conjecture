import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Ring.Parity

/-! The original faithful scalar has order twice the two-part of p-1.
Its positive p-power is minus itself. Only the primitive-root and actual
scalar-coordinate dictionary are supplied; the p-power equation is derived. -/
noncomputable section
set_option Elab.async false
namespace Feit.E7OrderSixOriginalScalarPositiveR50

theorem scalar_half_power {K : Type*} [Field K] (t : Kˣ) (r : ℕ)
    (ht : IsPrimitiveRoot (t : K) (2^(r+1))) : t^(2^r)=(-1 : Kˣ) := by
  apply Units.ext
  simpa using (ht.pow (by positivity)
    (show 2^(r+1)=(2^r)*2 by rw [pow_succ])).eq_neg_one_of_two_right

theorem scalar_positive_power {K : Type*} [Field K] (t : Kˣ) (p r : ℕ)
    (hp : 1<p) (hr : r=(p-1).factorization 2)
    (ht : IsPrimitiveRoot (t : K) (2^(r+1))) : t^p=(-1 : Kˣ)*t := by
  let m : ℕ := (p-1)/(2^r)
  have hproduct : 2^r*m=p-1 := by
    dsimp [m]
    rw [hr]
    exact Nat.ordProj_mul_ordCompl_eq_self (p-1) 2
  have hnot : ¬2∣m := by
    dsimp [m]
    rw [hr]
    exact Nat.not_dvd_ordCompl Nat.prime_two (by omega)
  have hm : Odd m := Nat.not_even_iff_odd.mp (fun he => hnot he.two_dvd)
  have hdecomp : p=2^r*m+1 := by omega
  apply Units.ext
  change (t : K)^p=(-1 : K)*(t : K)
  have hhalf : (t : K)^(2^r)=(-1 : K) := by
    exact congrArg (fun x : Kˣ => (x : K)) (scalar_half_power t r ht)
  rw [hdecomp, pow_succ, pow_mul, hhalf, hm.neg_one_pow]

/-- The SAME scalar embedding transports the original primitive-root choice. -/
theorem original_scalar_positive {K A : Type*} [Field K] [Group A]
    (scalar : Kˣ →* A) (t : Kˣ) (p r : ℕ) (hp : 1<p)
    (hr : r=(p-1).factorization 2) (ht : IsPrimitiveRoot (t : K) (2^(r+1)))
    (T epsilon : A) (hT : T=scalar t) (hEpsilon : epsilon=scalar (-1)) :
    T^p=epsilon*T := by
  rw [hT, hEpsilon, ← map_pow, scalar_positive_power t p r hp hr ht, map_mul]

#check _root_.Feit.E7OrderSixOriginalScalarPositiveR50.original_scalar_positive
end Feit.E7OrderSixOriginalScalarPositiveR50
