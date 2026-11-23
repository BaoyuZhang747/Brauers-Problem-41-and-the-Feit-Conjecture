import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! The actual principal unit in the field carrier of
`exc:cyclic-norm-matching`. Four divides B already suffices for its order;
the manuscript assumes eight. -/

noncomputable section
namespace Feit.CyclotomicNormUnit

theorem power_eq_one_add_odd_multiple {B : ℕ} (hfour : 4 ∣ B) (a : ℕ) :
    ∃ y : ℕ, (1 + B) ^ (2 ^ a) = 1 + B * 2 ^ a * (1 + 2 * y) := by
  have htwo : 2 ∣ B := dvd_trans (by decide : 2 ∣ 4) hfour
  have hdiv : 2 * B * 2 ∣ B ^ 2 := by
    obtain ⟨k, rfl⟩ := hfour
    exact ⟨k, by ring⟩
  obtain ⟨y, hy⟩ := ZMod.exists_one_add_mul_pow_prime_pow_eq
    (R := ℕ) (u := B) (v := 2) Nat.prime_two htwo hdiv 1 a
  exact ⟨y, by simpa only [mul_one, Nat.cast_ofNat, mul_comm (2 ^ a) B] using hy⟩

theorem principal_power_dvd_iff {B : ℕ} (hB : 0 < B) (hfour : 4 ∣ B)
    (a r : ℕ) : B * 2 ^ a ∣ (1 + B) ^ (2 ^ r) - 1 ↔ a ≤ r := by
  obtain ⟨y, hy⟩ := power_eq_one_add_odd_multiple hfour r
  rw [hy, Nat.add_sub_cancel_left, mul_assoc, Nat.mul_dvd_mul_iff_left hB]
  have hc : Nat.Coprime (2 ^ a) (1 + 2 * y) := by
    apply Nat.Coprime.pow_left
    exact Nat.coprime_two_left.mpr ⟨y, by omega⟩
  rw [hc.dvd_mul_right, Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)]

theorem principal_pow_eq_one_iff {B : ℕ} (hB : 0 < B) (hfour : 4 ∣ B)
    (a r : ℕ) : (1 + B : ZMod (B * 2 ^ a)) ^ (2 ^ r) = 1 ↔ a ≤ r := by
  have hle : 1 ≤ (1 + B) ^ (2 ^ r) := Nat.one_le_pow _ _ (by omega)
  have hmod : (1 + B : ZMod (B * 2 ^ a)) ^ (2 ^ r) = 1 ↔
      Nat.ModEq (B * 2 ^ a) ((1 + B) ^ (2 ^ r)) 1 := by
    rw [← Nat.cast_one (R := ZMod _), ← Nat.cast_add, ← Nat.cast_pow]
    exact ZMod.natCast_eq_natCast_iff _ _ _
  rw [hmod, Nat.ModEq.comm, Nat.modEq_iff_dvd' hle, principal_power_dvd_iff hB hfour]

theorem order_principal {B : ℕ} (hB : 0 < B) (hfour : 4 ∣ B) (a : ℕ) :
    orderOf (1 + B : ZMod (B * 2 ^ a)) = 2 ^ a := by
  cases a with
  | zero =>
    have h := (principal_pow_eq_one_iff hB hfour 0 0).mpr le_rfl
    simpa only [pow_zero, pow_one, orderOf_one] using congrArg orderOf h
  | succ a =>
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime_pow
      (fun h => (by omega : ¬a + 1 ≤ a) ((principal_pow_eq_one_iff hB hfour _ _).mp h))
      ((principal_pow_eq_one_iff hB hfour (a + 1) (a + 1)).mpr le_rfl)

theorem principal_isUnit {B : ℕ} (hfour : 4 ∣ B) (a : ℕ) :
    IsUnit (1 + B : ZMod (B * 2 ^ a)) := by
  rw [← Nat.cast_one (R := ZMod _), ← Nat.cast_add, ZMod.isUnit_iff_coprime]
  apply Nat.Coprime.mul_right
  · simp
  · apply Nat.Coprime.pow_right
    apply Nat.coprime_two_right.mpr
    obtain ⟨k, rfl⟩ := hfour
    exact ⟨2 * k, by omega⟩

def principalUnit {B : ℕ} (hfour : 4 ∣ B) (a : ℕ) : (ZMod (B * 2 ^ a))ˣ :=
  (principal_isUnit hfour a).unit

@[simp] theorem principalUnit_val {B : ℕ} (hfour : 4 ∣ B) (a : ℕ) :
    (principalUnit hfour a : ZMod (B * 2 ^ a)) = 1 + B := IsUnit.unit_spec _

theorem principalUnit_order {B : ℕ} (hB : 0 < B) (hfour : 4 ∣ B) (a : ℕ) :
    orderOf (principalUnit hfour a) = 2 ^ a := by
  rw [← orderOf_units, principalUnit_val, order_principal hB hfour]

theorem totient_mul_two_pow {B : ℕ} (htwo : 2 ∣ B) (a : ℕ) :
    Nat.totient (B * 2 ^ a) = Nat.totient B * 2 ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show B * 2 ^ (a + 1) = 2 * (B * 2 ^ a) by ring,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two (dvd_mul_of_dvd_left htwo _), ih]
    ring

end Feit.CyclotomicNormUnit
