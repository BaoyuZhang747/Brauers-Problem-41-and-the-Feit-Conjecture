import Feit.E8CubicOriginalPrimeCRTR51
import Feit.E8CubicOriginalLeastConductorR51

/-! The original CRT support really is a root modulus of the SAME global
residual. Each prime coordinate is the reduction of its literal cyclotomic
exponent. Root fixation therefore kills every selected local factor. The
finite residual factorization comes from the already proved restriction
kernel theorem; no root-modulus or conductor conclusion is a premise. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalSupportModulusR51
open E8CubicOriginalPrimeCRTR51 E8CubicOriginalRelativeCRTR51
  E8CubicOriginalRelativeUnitsR51 FiniteCyclotomicExponentTests
  CyclicNormGaloisRestriction E8CubicOriginalLeastConductorR51

theorem primeUnitCRT_reduction (n : ℕ) [NeZero n] (u : (ZMod n)ˣ)
    (p : n.primeFactors) :
    ZMod.unitsMap (dvd_pow_self (p : ℕ)
      (Nat.succ_ne_zero (n.factorization p - 1))) ((primeUnitCRT n u) p) =
      ZMod.unitsMap (Nat.dvd_of_mem_primeFactors p.property) u := by
  have hexp (q : n.primeFactors) : n.factorization q - 1 + 1 = n.factorization q := by
    apply Nat.sub_add_cancel
    exact (Nat.prime_of_mem_primeFactors q.property).factorization_pos_of_dvd
      (NeZero.ne n) (Nat.dvd_of_mem_primeFactors q.property)
  apply Units.ext
  change ((ZMod.castHom (dvd_pow_self (p : ℕ)
      (Nat.succ_ne_zero (n.factorization p - 1))) (ZMod (p : ℕ))).comp
    ((ZMod.ringEquivCongr
      (congrArg (fun k => (p : ℕ) ^ k) (hexp p).symm)).toRingHom.comp
      ((Pi.evalRingHom (fun q : n.primeFactors =>
        ZMod ((q : ℕ) ^ n.factorization q)) p).comp
          (ZMod.equivPi n (NeZero.ne n)).toRingHom))) (u : ZMod n) = _
  have he : ((ZMod.castHom (dvd_pow_self (p : ℕ)
      (Nat.succ_ne_zero (n.factorization p - 1))) (ZMod (p : ℕ))).comp
    ((ZMod.ringEquivCongr
      (congrArg (fun k => (p : ℕ) ^ k) (hexp p).symm)).toRingHom.comp
      ((Pi.evalRingHom (fun q : n.primeFactors =>
        ZMod ((q : ℕ) ^ n.factorization q)) p).comp
          (ZMod.equivPi n (NeZero.ne n)).toRingHom))) =
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod (p : ℕ)) :=
    Subsingleton.elim _ _
  exact RingHom.congr_fun he (u : ZMod n)

theorem originalPrimaryCRT_reduction (a n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n)
    (sigma : (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup)
    (p : n.primeFactors) :
    ZMod.unitsMap (dvd_pow_self (p : ℕ)
      (Nat.succ_ne_zero (n.factorization p - 1)))
        ((originalPrimaryCRT a n hcop sigma).2 p) =
      ZMod.unitsMap (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors p.property)
        (3 ^ (a + 1))) (exponentEquiv (3 ^ (a + 1) * n) sigma.val) := by
  change ZMod.unitsMap _ ((primeUnitCRT n
    (originalRelativeCRTEquiv a n hcop sigma).2) p) = _
  rw [primeUnitCRT_reduction]
  change ZMod.unitsMap _
    (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))
      (exponentEquiv (3 ^ (a + 1) * n) sigma.val)).2 = _
  rw [CyclotomicNormUnit.crtEquiv_snd, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]

/-- Actual prime-root fixation forces the original exponent to be one
modulo that prime, independently of any selected CRT coordinate. -/
theorem original_exponent_reduction_eq_one (m p : ℕ) [NeZero m]
    (hp : p.Prime) (hpm : p ∣ m)
    (sigma : cyclotomicField m ≃ₐ[ℚ] cyclotomicField m)
    (hfix : ∀ z : cyclotomicField m, z ^ p = 1 → sigma z = z) :
    ZMod.unitsMap hpm (exponentEquiv m sigma) = 1 := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  letI : Fact (1 < p) := ⟨hp.one_lt⟩
  let eta : cyclotomicField p := IsCyclotomicExtension.zeta p ℚ (cyclotomicField p)
  have heta : IsPrimitiveRoot eta p := IsCyclotomicExtension.zeta_spec p ℚ (cyclotomicField p)
  let xi : cyclotomicField m := IntermediateField.inclusion (cyclotomicField_le_of_dvd hpm) eta
  have hxi : IsPrimitiveRoot xi p :=
    heta.map_of_injective (f := IntermediateField.inclusion (cyclotomicField_le_of_dvd hpm))
      (IntermediateField.inclusion _).injective
  have hxim : xi ^ m = 1 := (hxi.pow_eq_one_iff_dvd m).mpr hpm
  obtain ⟨c, _, hc⟩ :=
    (IsCyclotomicExtension.zeta_spec m ℚ (cyclotomicField m)).eq_pow_of_pow_eq_one hxim
  have hred : ZMod.unitsMap hpm (exponentEquiv m sigma) = hxi.autToPow ℚ sigma :=
    CyclotomicNormUnit.autToPow_power hpm
      (IsCyclotomicExtension.zeta_spec m ℚ (cyclotomicField m)) hxi c hc.symm sigma
  rw [hred]
  apply Units.ext
  apply ZMod.val_injective
  have he : (hxi.autToPow ℚ sigma : ZMod p).val = 1 := by
    apply hxi.pow_inj (ZMod.val_lt _) hp.one_lt
    rw [hxi.autToPow_spec ℚ sigma, hfix xi hxi.pow_eq_one, pow_one]
  simpa only [Units.val_one, ZMod.val_one] using he

/-- The support-root-modulus property is derived from the actual finite
factorization of b and the internally constructed original CRT. -/
theorem original_support_root_modulus
    (a n : ℕ) [NeZero n] (hcop : Nat.Coprime 3 n)
    (bE : (IntermediateField.restrict (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))).fixingSubgroup →*
      cyclotomicClosureˣ)
    (b : (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup →* cyclotomicClosureˣ)
    (hfactor : bE.comp (restriction (cyclotomicField 3) (cyclotomicField (3 ^ (a + 1) * n))
      (cyclotomicField_le_of_dvd
        (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))
      (cyclotomicField_le_closure (NeZero.pos (3 ^ (a + 1) * n)))) = b)
    (bp : (p : n.primeFactors) → (ZMod (p : ℕ))ˣ →* cyclotomicClosureˣ)
    (s : Finset n.primeFactors)
    (hprod : ∀ sigma, bE sigma = ∏ p ∈ s, bp p
      (ZMod.unitsMap (dvd_pow_self (p : ℕ)
        (Nat.succ_ne_zero (n.factorization p - 1)))
          ((originalPrimaryCRT a n hcop sigma).2 p))) :
    RootModulus (cyclotomicField 3) (cyclotomicField_le_closure (by decide : 0 < 3))
      b (∏ p ∈ s, (p : ℕ)) := by
  refine ⟨Finset.prod_pos (fun p _ => (Nat.prime_of_mem_primeFactors p.property).pos), ?_⟩
  intro sigma hfix
  let pi := restriction (cyclotomicField 3) (cyclotomicField (3 ^ (a + 1) * n))
    (cyclotomicField_le_of_dvd
      (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))
    (cyclotomicField_le_closure (NeZero.pos (3 ^ (a + 1) * n)))
  have hb : b sigma = bE (pi sigma) := (DFunLike.congr_fun hfactor sigma).symm
  rw [hb, hprod]
  apply Finset.prod_eq_one
  intro p hps
  rw [originalPrimaryCRT_reduction]
  have hroots (z : cyclotomicField (3 ^ (a + 1) * n)) (hz : z ^ (p : ℕ) = 1) :
      (pi sigma).val z = z := by
    apply (IntermediateField.inclusion
      (cyclotomicField_le_closure (NeZero.pos (3 ^ (a + 1) * n)))).injective
    refine (restriction_commutes (cyclotomicField 3)
      (cyclotomicField (3 ^ (a + 1) * n))
      (cyclotomicField_le_of_dvd
        (dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.succ_ne_zero a)) n))
      (cyclotomicField_le_closure (NeZero.pos (3 ^ (a + 1) * n))) sigma z).trans ?_
    apply hfix
    have hd : (p : ℕ) ∣ ∏ q ∈ s, (q : ℕ) := Finset.dvd_prod_of_mem (fun q : n.primeFactors => (q : ℕ)) hps
    obtain ⟨d, hd⟩ := hd
    rw [hd, pow_mul, ← map_pow, hz, map_one, one_pow]
  rw [original_exponent_reduction_eq_one _ _ (Nat.prime_of_mem_primeFactors p.property)
    (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors p.property) (3 ^ (a + 1)))
    (pi sigma).val hroots, map_one]

end Feit.E8CubicOriginalSupportModulusR51
