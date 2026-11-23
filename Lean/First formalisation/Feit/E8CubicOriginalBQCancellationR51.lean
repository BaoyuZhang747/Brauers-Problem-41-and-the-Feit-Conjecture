import Feit.E8CubicOriginalEtaGeneratorsR51

/-! The original CRT/Galois cancellation in the b(Q)=1 step. The same
ordinary character and nonzero coset value are used throughout. The
geometric power conjugacy is an explicit application obligation, discharged
by the torus norm/conjugacy construction, not a cited background outcome. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalBQCancellationR51
open E8CubicOriginalEtaGeneratorsR51

theorem original_bQ_one
    {A : Type*} [Group A] [Finite A]
    (X : Irr A) (h : A) (hx : X.closureValue h ≠ 0)
    (r d m a : ℕ) (horder : orderOf h = r * d)
    (hcop : r.Coprime d) (ha : a.Coprime d) (hmd : m ∣ d)
    (h3 : 3 ∣ r) (q : (ZMod m)ˣ)
    (haq : ZMod.unitOfCoprime a (ha.coprime_dvd_right hmd) = q⁻¹)
    (b : (ZMod m)ˣ →* cyclotomicClosureˣ)
    (zeta : cyclotomicClosure) (hzeta : IsPrimitiveRoot zeta 3)
    (hphase : ∀ k : ℕ, ∀ hk : k.Coprime (r * d),
      ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      sigma zeta = zeta →
      (∀ z : cyclotomicClosure, z ^ orderOf h = 1 → sigma z = z ^ k) →
      sigma (X.closureValue h) =
        (b (ZMod.unitOfCoprime k
          (hk.coprime_dvd_right (dvd_mul_of_dvd_right hmd r))) : cyclotomicClosure) *
          X.closureValue h)
    (hpower : ∀ k : ℕ, ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ z : cyclotomicClosure, z ^ orderOf h = 1 → sigma z = z ^ k) →
      sigma (X.closureValue h) = X.closureValue (h ^ k))
    (hconj : ∀ k : ℕ, k ≡ 1 [MOD r] → k ≡ a [MOD d] →
      ∃ g : A, g * (h ^ k) * g⁻¹ = h) : b q = 1 := by
  obtain ⟨k, hkr, hka, hk⟩ := original_generator_crt r d a hcop ha
  obtain ⟨sigma, hroots⟩ := exists_original_root_power_action (orderOf h) k
    (orderOf_pos h) (by simpa only [horder] using hk)
  have hzorder : zeta ^ orderOf h = 1 := by
    obtain ⟨t, ht⟩ := dvd_mul_of_dvd_left h3 d
    rw [horder, ht, pow_mul, hzeta.pow_eq_one, one_pow]
  have hfix : sigma zeta = zeta := by
    rw [hroots zeta hzorder]
    exact (pow_eq_pow_of_modEq (Nat.ModEq.of_dvd h3 hkr) hzeta.pow_eq_one).trans
      (pow_one zeta)
  have hv : X.closureValue (h ^ k) = X.closureValue h := by
    obtain ⟨g, hg⟩ := hconj k hkr hka
    apply Subtype.ext
    simp only [Irr.closureValue_coe]
    have he := X.apply_conj (h ^ k) g
    rw [hg] at he
    exact he.symm
  let hkm : k.Coprime m := hk.coprime_dvd_right (dvd_mul_of_dvd_right hmd r)
  have hb : b (ZMod.unitOfCoprime k hkm) = 1 := by
    apply Units.ext
    have he := (hphase k hk sigma hfix hroots).symm.trans ((hpower k sigma hroots).trans hv)
    change (b (ZMod.unitOfCoprime k hkm) : cyclotomicClosure) = 1
    apply mul_right_cancel₀ hx
    simpa only [one_mul] using he
  have he : ZMod.unitOfCoprime k hkm =
      ZMod.unitOfCoprime a (ha.coprime_dvd_right hmd) := by
    apply Units.ext
    simp only [ZMod.coe_unitOfCoprime]
    exact (ZMod.natCast_eq_natCast_iff k a m).mpr (Nat.ModEq.of_dvd hmd hka)
  rw [he, haq, map_inv] at hb
  exact inv_eq_one.mp hb

end Feit.E8CubicOriginalBQCancellationR51
