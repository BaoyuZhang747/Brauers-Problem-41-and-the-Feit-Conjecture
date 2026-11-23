import Feit.TrialityA2OriginalParameterR49

/-! The actual T4 normalizer word acts by inversion on the central torus.
Its powers therefore have only the two indicated values at the SAME
parameter. This does not require that the word itself have order two.
The final lemma uses the original injective coordinate map and actual
q-power orbit witness to derive the input of ParameterR49. -/
set_option Elab.async false
namespace Feit.TrialityOriginalNormalizerPowerR51

variable {Z : Type*} [Group Z]

theorem original_nat_power (a : MulAut Z) (z : Z)
    (hinv : a z = z⁻¹) (k : ℕ) : (a ^ k) z = z ∨ (a ^ k) z = z⁻¹ := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rw [pow_succ', MulAut.mul_apply]
    rcases ih with h | h
    · exact Or.inr (by rw [h]; exact hinv)
    · exact Or.inl (by rw [h, map_inv, hinv, inv_inv])

theorem original_integer_power (a : MulAut Z) (z : Z)
    (hinv : a z = z⁻¹) (k : ℤ) : (a ^ k) z = z ∨ (a ^ k) z = z⁻¹ := by
  cases k with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using original_nat_power a z hinv n
  | negSucc n =>
    have hi : a⁻¹ z = z⁻¹ := by
      apply a.injective
      simp only [MulAut.apply_inv_self, map_inv, hinv, inv_inv]
    simpa only [zpow_negSucc, ← inv_pow] using original_nat_power a⁻¹ z hi (n + 1)

theorem original_q_power_class
    {A T : Type*} [Group A] [Group T]
    (act : A →* MulAut Z) (a : A) (j : T →* Z)
    (hj : Function.Injective j) (t : T) (q : ℕ) (k : ℤ)
    (hinv : act a (j t) = (j t)⁻¹)
    (horbit : act (a ^ k) (j t) = j (t ^ q)) :
    t ^ q = t ∨ t ^ q = t⁻¹ := by
  have h := original_integer_power (act a) (j t) hinv k
  rw [← map_zpow, horbit] at h
  rcases h with h | h
  · exact Or.inl (hj h)
  · exact Or.inr (hj (by simpa only [map_inv] using h))

end Feit.TrialityOriginalNormalizerPowerR51
