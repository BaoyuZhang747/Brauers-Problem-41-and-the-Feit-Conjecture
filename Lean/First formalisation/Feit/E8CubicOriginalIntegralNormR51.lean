import Feit.CyclotomicConjugation
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! The original eta scalar is a natural number. The SAME integral value z
has cubic scalar returns under coefficient automorphisms fixing a primitive
cube root. This forces its norm to be fixed by every coefficient automorphism,
then rational and integral. Positivity produces a natural number. No norm,
field intersection, or rationality conclusion is a premise. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalIntegralNormR51

theorem original_cubic_root_norm (b : cyclotomicClosure) (hb : b ^ 3 = 1) :
    b * closureConjugation b = 1 := by
  apply Subtype.ext
  rw [IntermediateField.coe_mul, closureConjugation_coe]
  change (b : ℂ) * star (b : ℂ) = 1
  have hpow : (b : ℂ) ^ 3 = 1 :=
    congrArg (fun x : cyclotomicClosure => (x : ℂ)) hb
  have hn := Complex.norm_eq_one_of_pow_eq_one hpow (by decide : 3 ≠ 0)
  rw [Complex.star_def, Complex.mul_conj', hn]
  norm_num

theorem original_primitive_cube_conjugate (zeta : cyclotomicClosure)
    (hzeta : IsPrimitiveRoot zeta 3) : closureConjugation zeta = zeta ^ 2 := by
  apply mul_left_cancel₀ (hzeta.ne_zero (by decide))
  rw [original_cubic_root_norm zeta hzeta.pow_eq_one, ← pow_succ', hzeta.pow_eq_one]

theorem original_cube_root_action (zeta : cyclotomicClosure)
    (hzeta : IsPrimitiveRoot zeta 3)
    (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) :
    sigma zeta = zeta ∨ sigma zeta = closureConjugation zeta := by
  have hs : (sigma zeta) ^ 3 = 1 := by rw [← map_pow, hzeta.pow_eq_one, map_one]
  obtain ⟨i, hi, he⟩ := hzeta.eq_pow_of_pow_eq_one hs
  interval_cases i
  · have hbad : sigma zeta = 1 := by simpa using he.symm
    exact False.elim ((hzeta.map_of_injective sigma.injective).ne_one (by decide) hbad)
  · exact Or.inl (by simpa using he.symm)
  · exact Or.inr (he.symm.trans (original_primitive_cube_conjugate zeta hzeta).symm)

theorem original_norm_fixed (z zeta : cyclotomicClosure)
    (hzeta : IsPrimitiveRoot zeta 3)
    (hphase : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      sigma zeta = zeta → ∃ b : cyclotomicClosure, b ^ 3 = 1 ∧ sigma z = b * z) :
    ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      sigma (z * closureConjugation z) = z * closureConjugation z := by
  have hrelative (sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
      (hfix : sigma zeta = zeta) :
      sigma (z * closureConjugation z) = z * closureConjugation z := by
    obtain ⟨b, hb, hz⟩ := hphase sigma hfix
    calc
      sigma (z * closureConjugation z) =
          (b * z) * (closureConjugation b * closureConjugation z) := by
        rw [map_mul, ← closureConjugation_commute sigma z, hz, map_mul]
      _ = (b * closureConjugation b) * (z * closureConjugation z) := by ring
      _ = z * closureConjugation z := by rw [original_cubic_root_norm b hb, one_mul]
  have hconj : closureConjugation (z * closureConjugation z) =
      z * closureConjugation z := by
    rw [map_mul, closureConjugation_involutive z, mul_comm]
  intro sigma
  rcases original_cube_root_action zeta hzeta sigma with hs | hs
  · exact hrelative sigma hs
  · have hfix : (closureConjugation * sigma) zeta = zeta := by
      change closureConjugation (sigma zeta) = zeta
      rw [hs, closureConjugation_involutive zeta]
    have h := hrelative (closureConjugation * sigma) hfix
    change closureConjugation (sigma (z * closureConjugation z)) =
      z * closureConjugation z at h
    apply closureConjugation.injective
    exact h.trans hconj.symm

theorem original_integral_norm_nat (z zeta : cyclotomicClosure)
    (hzeta : IsPrimitiveRoot zeta 3) (hz : IsIntegral ℤ (z : ℂ))
    (hphase : ∀ sigma : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      sigma zeta = zeta → ∃ b : cyclotomicClosure, b ^ 3 = 1 ∧ sigma z = b * z) :
    ∃ n : ℕ, (z : ℂ) * star (z : ℂ) = (n : ℂ) := by
  have hfixed := original_norm_fixed z zeta hzeta hphase
  obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp
    ((InfiniteGalois.mem_bot_iff_fixed (z * closureConjugation z)).mpr hfixed)
  have hrC : (r : ℂ) = (z : ℂ) * star (z : ℂ) := by
    simpa using
      congrArg (fun x : cyclotomicClosure => (x : ℂ)) hr
  have hi : IsIntegral ℤ ((z : ℂ) * star (z : ℂ)) :=
    hz.mul (IsIntegral.map (Complex.conjAe.restrictScalars ℤ).toAlgHom hz)
  have hir : IsIntegral ℤ r := by
    apply (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp
    change IsIntegral ℤ (r : ℂ)
    rw [hrC]
    exact hi
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hir
  have hkC : (k : ℂ) = (z : ℂ) * star (z : ℂ) := by
    calc
      (k : ℂ) = (r : ℂ) := by exact_mod_cast hk
      _ = _ := hrC
  have hkR : (k : ℝ) = Complex.normSq (z : ℂ) := by
    simpa only [Complex.intCast_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] using
      congrArg Complex.re hkC
  have hk0 : 0 ≤ k := by
    have h : (0 : ℝ) ≤ k := hkR.symm ▸ Complex.normSq_nonneg (z : ℂ)
    exact_mod_cast h
  refine ⟨k.toNat, ?_⟩
  rw [← hkC]
  exact_mod_cast (Int.toNat_of_nonneg hk0).symm

end Feit.E8CubicOriginalIntegralNormR51
