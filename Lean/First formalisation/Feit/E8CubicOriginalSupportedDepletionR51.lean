import Feit.E8CubicOriginalDepletionR51

/-! The stronger constant-support removal required by the original
individual-order and exceptional-seven arguments. Previous depletion
exports remain unchanged; this theorem also tracks the removed primes. -/
namespace Feit.E8CubicOriginalSupportedDepletionR51

theorem exists_original_supported_exponent (m r : ℕ) (hr : 0 < r)
    (hsupport : ∀ p, p.Prime → p ∣ m → Nat.ModEq 3 p 1) :
    ∃ u : ℕ, 0 < u ∧ u ∣ r ∧ Nat.ModEq 3 u 1 ∧ u.Coprime 30 ∧
      (r / u).Coprime m ∧ (∀ p, p.Prime → p ∣ u → p ∣ m) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hc : r.Coprime m
    · refine ⟨1, by omega, one_dvd r, Nat.ModEq.refl 1, by simp,
        by simpa using hc, ?_⟩
      intro p hp hpu
      exact (hp.not_dvd_one hpu).elim
    obtain ⟨ell, hell, hellr, hellm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    have hr' : 0 < r / ell := Nat.div_pos (Nat.le_of_dvd hr hellr) hell.pos
    obtain ⟨v, hv, hvr, hvm, hvc, hfinal, hvsupport⟩ :=
      ih (r / ell) (Nat.div_lt_self hr hell.one_lt) hr'
    have hellmod := hsupport ell hell hellm
    have hellcop := E8CubicOriginalDepletionR51.prime_one_mod_three_coprime_thirty
      hell hellmod
    refine ⟨ell * v, Nat.mul_pos hell.pos hv,
      Nat.mul_dvd_of_dvd_div hellr hvr, ?_, hellcop.mul_left hvc, ?_, ?_⟩
    · simpa using hellmod.mul hvm
    · simpa only [Nat.div_div_eq_div_mul] using hfinal
    · intro p hp hpu
      rcases hp.dvd_mul.mp hpu with hpell | hpv
      · exact hpell.trans hellm
      · exact hvsupport p hp hpv

end Feit.E8CubicOriginalSupportedDepletionR51
