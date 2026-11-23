import Feit.CentralCocycleExtension

/-! The scalar calculation in exc:e7-mixed-factor-extension.  This is the
displayed lower factor identity, with a general involutive sign.  It does
not supply the original subgroup coordinates or their multiplication law. -/
noncomputable section
namespace Feit.E7MixedFactorSignR48

variable {Z : Type*} [CommGroup Z]

theorem sign_odd_power (s : Z) (hs : s ^ 2 = 1) {p : ℕ} (hp : Odd p) :
    s ^ p = s := by
  obtain ⟨n, rfl⟩ := hp
  rw [pow_add, pow_mul, hs, one_pow, pow_one, one_mul]

theorem iterate_power (eta s : Z) (hs : s ^ 2 = 1) {p : ℕ}
    (hp : Odd p) (hpos : 0 < p) (heta : eta ^ (p - 1) = s) (k : ℕ) :
    eta ^ (p ^ k) = s ^ k * eta := by
  have he : eta ^ p = s * eta := by
    calc
      eta ^ p = eta ^ ((p - 1) + 1) := by rw [Nat.sub_add_cancel hpos]
      _ = s * eta := by rw [pow_add, heta, pow_one]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pow_mul, ih, mul_pow, he]
      have hsk : (s ^ k) ^ p = s ^ k := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, sign_odd_power s hs hp]
      rw [hsk, pow_succ]
      ac_rfl

/-- The unreduced normal form ratio is the SAME sign as the upper factor
lambda(e)^k, when lambda(delta) is s. -/
theorem lower_factor_ratio (eta s : Z) (hs : s ^ 2 = 1) {p : ℕ}
    (hp : Odd p) (hpos : 0 < p) (heta : eta ^ (p - 1) = s) (k v : ℕ) :
    eta ^ v / eta ^ (p ^ k * v) = s ^ (k * v) := by
  have hsi : s⁻¹ = s := by
    apply inv_eq_of_mul_eq_one_left
    simpa only [pow_two] using hs
  calc
    eta ^ v / eta ^ (p ^ k * v) = (s ^ (k * v))⁻¹ := by
      rw [pow_mul, iterate_power eta s hs hp hpos heta, mul_pow, ← pow_mul]
      simp only [div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = s ^ (k * v) := by rw [← inv_pow, hsi]

end Feit.E7MixedFactorSignR48
