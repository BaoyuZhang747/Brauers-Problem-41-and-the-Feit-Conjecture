import Feit.Conductor
import Mathlib.Data.Nat.Prime.Basic

/-! # The sign in the fully ramified transfer of Section 14

The exclusion of conductors congruent to two modulo four and the sign
calculation are proved for the actual complex cyclotomic fields and scalars.
-/

namespace Feit.ConjectureE

theorem cyclotomicField_double_odd {d : ℕ} (hd : Odd d) :
    cyclotomicField (2 * d) = cyclotomicField d := by
  apply le_antisymm _ (cyclotomicField_le_of_dvd (dvd_mul_left d 2))
  apply IntermediateField.adjoin_le_iff.mpr
  intro z hz
  change z ^ (2 * d) = 1 at hz
  have hz' : (z ^ d) ^ 2 = 1 := by simpa [← pow_mul, Nat.mul_comm] using hz
  rcases sq_eq_one_iff.mp hz' with h | h
  · exact mem_cyclotomicField_of_pow_eq_one h
  · have hn : (-z) ^ d = 1 := by rw [hd.neg_pow, h, neg_neg]
    simpa using (cyclotomicField d).neg_mem (mem_cyclotomicField_of_pow_eq_one hn)

theorem conductor_mod_four_ne_two (K : IntermediateField ℚ ℂ) :
    conductor K % 4 ≠ 2 := by
  intro he
  have hn : conductor K ≠ 0 := by omega
  have hK := conductor_ne_zero_iff.mp hn
  let d := conductor K / 2
  have hd : Odd d := ⟨conductor K / 4, by dsimp [d]; omega⟩
  have hnd : conductor K = 2 * d := by dsimp [d]; omega
  have hle := le_cyclotomicField_conductor hK
  rw [hnd, cyclotomicField_double_odd hd] at hle
  have hmin := conductor_le (K := K) (m := d) (by omega) hle
  omega

/-- A sign cannot remove any prime power in the order of a conductor root.
This holds for every complex scalar of such order and every square root of one. -/
theorem orderOf_dvd_sign_mul {ε z : ℂ} (hε : ε ^ 2 = 1)
    (hn : orderOf z % 4 ≠ 2) : orderOf z ∣ orderOf (ε * z) := by
  let m := orderOf (ε * z)
  have hp : (ε * z) ^ m = 1 := pow_orderOf_eq_one _
  have hz : z ^ (2 * m) = 1 := by
    calc
      z ^ (2 * m) = ((ε * z) ^ 2) ^ m := by rw [pow_mul, mul_pow, hε, one_mul]
      _ = ((ε * z) ^ m) ^ 2 := pow_right_comm _ _ _
      _ = 1 := by rw [hp, one_pow]
  have hdiv := orderOf_dvd_of_pow_eq_one hz
  by_cases ho : Odd (orderOf z)
  · exact ho.coprime_two_right.dvd_of_dvd_mul_left hdiv
  · have h4 : 4 ∣ orderOf z := by
      rw [Nat.odd_iff] at ho
      omega
    have h4m := h4.trans hdiv
    have h2m : 2 ∣ m := by omega
    have hepow : ε ^ m = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one hε).trans h2m)
    rw [mul_pow, hepow, one_mul] at hp
    exact orderOf_dvd_of_pow_eq_one hp

end Feit.ConjectureE
