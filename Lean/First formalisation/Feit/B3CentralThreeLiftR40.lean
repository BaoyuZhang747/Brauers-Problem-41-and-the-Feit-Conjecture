import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Center

/-! The literal order-forty lift for the two exceptional characters of
6.Omega7(3). The original quotient, involution and automorphism are retained.
Only the central kernel's exponent three is used. -/

namespace Feit.B3CentralThreeLiftR40

variable {N Q : Type*} [Group N] [Group Q]

/-- The explicit eighty-first power of any lift has the required order. -/
theorem exists_order_forty_lift
    (p : N →* Q) (hp : Function.Surjective p)
    (hcube : ∀ z ∈ p.ker, z ^ 3 = 1)
    (u : Q) (hu : orderOf u = 40) :
    ∃ x : N, p x = u ∧ orderOf x = 40 := by
  obtain ⟨t, ht⟩ := hp u
  have hu40 : u ^ 40 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have htker : t ^ 40 ∈ p.ker := by
    change p (t ^ 40) = 1
    rw [map_pow, ht, hu40]
  have ht3 : (t ^ 40) ^ 3 = 1 := hcube _ htker
  have himage : p (t ^ 81) = u := by
    rw [map_pow, ht, show 81 = 40 * 2 + 1 by decide, pow_add, pow_mul,
      hu40, one_pow, pow_one, one_mul]
  have hpow : (t ^ 81) ^ 40 = 1 := by
    rw [pow_right_comm, show 81 = 3 * 27 by decide, pow_mul, ht3, one_pow]
  refine ⟨t ^ 81, himage, Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one hpow) ?_⟩
  have hdiv : orderOf (p (t ^ 81)) ∣ orderOf (t ^ 81) := orderOf_map_dvd p (t ^ 81)
  rw [himage, hu] at hdiv
  exact hdiv

/-- A central exponent-three fiber contains at most one fortieth root of one. -/
theorem eq_of_same_image_pow_forty
    (p : N →* Q) (hcentral : p.ker ≤ Subgroup.center N)
    (hcube : ∀ z ∈ p.ker, z ^ 3 = 1)
    {x y : N} (hxy : p x = p y) (hx : x ^ 40 = 1) (hy : y ^ 40 = 1) :
    x = y := by
  let d := x * y⁻¹
  have hdker : d ∈ p.ker := by
    change p (x * y⁻¹) = 1
    rw [map_mul, map_inv, hxy, mul_inv_cancel]
  have hd3 : d ^ 3 = 1 := hcube d hdker
  have hdy : Commute d y := by
    exact (Subgroup.mem_center_iff.mp (hcentral hdker) y).symm
  have hdx : d * y = x := by simp only [d, mul_assoc, inv_mul_cancel, mul_one]
  have hd40 : d ^ 40 = 1 := by
    have he := hdy.mul_pow 40
    rw [hdx, hx, hy, mul_one] at he
    exact he.symm
  have hdorder : orderOf d ∣ 1 := by
    have he := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hd3)
      (orderOf_dvd_of_pow_eq_one hd40)
    have hgcd : Nat.gcd 3 40 = 1 := by decide
    rw [hgcd] at he
    exact he
  have hd : d = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hdorder)
  simpa only [hd, one_mul] using hdx.symm

/-- The same lift is fixed by the original automorphism, and its twentieth
power is the original involution. Neither fact is a prescribed lift input. -/
theorem exists_fixed_order_forty_lift
    (p : N →* Q) (hp : Function.Surjective p)
    (hcentral : p.ker ≤ Subgroup.center N)
    (hcube : ∀ z ∈ p.ker, z ^ 3 = 1)
    (a : MulAut N) (aQ : MulAut Q)
    (hcov : ∀ n : N, p (a n) = aQ (p n))
    (u : Q) (hu : orderOf u = 40) (hfixed : aQ u = u)
    (z : N) (hz : z ^ 2 = 1) (hzimage : p z = u ^ 20) :
    ∃ x : N, p x = u ∧ orderOf x = 40 ∧ a x = x ∧ x ^ 20 = z := by
  obtain ⟨x, hpx, hx⟩ := exists_order_forty_lift p hp hcube u hu
  have hx40 : x ^ 40 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hax : a x = x := by
    apply eq_of_same_image_pow_forty p hcentral hcube
    · rw [hcov, hpx, hfixed]
    · rw [← map_pow, hx40, map_one]
    · exact hx40
  have hx20 : x ^ 20 = z := by
    apply eq_of_same_image_pow_forty p hcentral hcube
    · rw [map_pow, hpx, hzimage]
    · rw [pow_right_comm, hx40, one_pow]
    · rw [show 40 = 2 * 20 by decide, pow_mul, hz, one_pow]
  exact ⟨x, hpx, hx, hax, hx20⟩

end Feit.B3CentralThreeLiftR40
