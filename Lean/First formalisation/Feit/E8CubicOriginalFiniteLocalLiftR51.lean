import Feit.E8CubicOriginalPureFourR51

/-! Finite local lifts for the original residual character. A given finite
exponent which is trivial off p is extended while fixing the roots of any
specified order coprime to p. The actual original finite automorphism is
preserved on every field element. No global pure-local lift is claimed. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalFiniteLocalLiftR51
open FiniteCyclotomicExponentTests E8CubicOriginalPureFourR51

theorem exists_original_local_unit_extension
    (m d p : ℕ) [NeZero m] (hd : 0 < d) (hp : p.Prime) (hpd : p.Coprime d)
    (u : (ZMod m)ˣ) (hu : ZMod.unitsMap (Nat.ordCompl_dvd m p) u = 1) :
    ∃ (L : ℕ) (hL : 0 < L) (hmL : m ∣ L) (hdL : d ∣ L) (v : (ZMod L)ˣ),
      ZMod.unitsMap hmL v = u ∧ ZMod.unitsMap hdL v = 1 := by
  let q := p ^ m.factorization p
  let c := ordCompl[p] m
  have hqc : q.Coprime c := (Nat.coprime_ordCompl hp (NeZero.ne m)).pow_left _
  have hqcd : q.Coprime (c * d) := hqc.mul_right (hpd.pow_left _)
  have hmul : q * c = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hq : 0 < q := pow_pos hp.pos _
  have hc : 0 < c := Nat.ordCompl_pos p (NeZero.ne m)
  let L := q * (c * d)
  have hL : 0 < L := Nat.mul_pos hq (Nat.mul_pos hc hd)
  have hmL : m ∣ L := ⟨d, by dsimp only [L]; rw [← mul_assoc, hmul]⟩
  have hdL : d ∣ L := dvd_mul_of_dvd_right (dvd_mul_left d c) q
  let v : (ZMod L)ˣ := (CyclotomicNormUnit.crtEquiv hqcd).symm
    (ZMod.unitsMap (Nat.ordProj_dvd m p) u, 1)
  have hvq : ZMod.unitsMap (dvd_mul_right q (c * d)) v =
      ZMod.unitsMap (Nat.ordProj_dvd m p) u := by
    rw [← CyclotomicNormUnit.crtEquiv_fst hqcd]
    exact congrArg Prod.fst ((CyclotomicNormUnit.crtEquiv hqcd).apply_symm_apply _)
  have hvcd : ZMod.unitsMap (dvd_mul_left (c * d) q) v = 1 := by
    rw [← CyclotomicNormUnit.crtEquiv_snd hqcd]
    exact congrArg Prod.snd ((CyclotomicNormUnit.crtEquiv hqcd).apply_symm_apply _)
  have hvc : ZMod.unitsMap (dvd_mul_of_dvd_right (dvd_mul_right c d) q) v = 1 := by
    have he := congrArg (ZMod.unitsMap (dvd_mul_right c d)) hvcd
    simpa only [← MonoidHom.comp_apply, ZMod.unitsMap_comp, map_one] using he
  have hvd : ZMod.unitsMap hdL v = 1 := by
    have he := congrArg (ZMod.unitsMap (dvd_mul_left d c)) hvcd
    simpa only [← MonoidHom.comp_apply, ZMod.unitsMap_comp, map_one] using he
  let e : (ZMod m)ˣ ≃* (ZMod q)ˣ × (ZMod c)ˣ :=
    (Units.mapEquiv (ZMod.ringEquivCongr hmul.symm).toMulEquiv).trans
      (CyclotomicNormUnit.crtEquiv hqc)
  have hefst (w : (ZMod m)ˣ) :
      (e w).1 = ZMod.unitsMap (Nat.ordProj_dvd m p) w := by
    apply Units.ext
    change ((RingHom.fst (ZMod q) (ZMod c)).comp
      ((ZMod.chineseRemainder hqc).toRingHom.comp
        (ZMod.ringEquivCongr hmul.symm).toRingHom)) (w : ZMod m) = _
    have he : ((RingHom.fst (ZMod q) (ZMod c)).comp
      ((ZMod.chineseRemainder hqc).toRingHom.comp
        (ZMod.ringEquivCongr hmul.symm).toRingHom)) =
        ZMod.castHom (Nat.ordProj_dvd m p) (ZMod q) := Subsingleton.elim _ _
    exact RingHom.congr_fun he (w : ZMod m)
  have hesnd (w : (ZMod m)ˣ) :
      (e w).2 = ZMod.unitsMap (Nat.ordCompl_dvd m p) w := by
    apply Units.ext
    change ((RingHom.snd (ZMod q) (ZMod c)).comp
      ((ZMod.chineseRemainder hqc).toRingHom.comp
        (ZMod.ringEquivCongr hmul.symm).toRingHom)) (w : ZMod m) = _
    have he : ((RingHom.snd (ZMod q) (ZMod c)).comp
      ((ZMod.chineseRemainder hqc).toRingHom.comp
        (ZMod.ringEquivCongr hmul.symm).toRingHom)) =
        ZMod.castHom (Nat.ordCompl_dvd m p) (ZMod c) := Subsingleton.elim _ _
    exact RingHom.congr_fun he (w : ZMod m)
  refine ⟨L, hL, hmL, hdL, v, ?_, hvd⟩
  apply e.injective
  apply Prod.ext
  · rw [hefst, hefst, ← MonoidHom.comp_apply, ZMod.unitsMap_comp]
    exact hvq
  · rw [hesnd, hesnd, ← MonoidHom.comp_apply, ZMod.unitsMap_comp, hu]
    exact hvc

/-- Extend the actual finite automorphism and simultaneously fix only the
specified finite root order. The finite exponent and all original values
are preserved, which allows the same residual b to be evaluated. -/
theorem exists_original_finite_local_lift
    (m d p : ℕ) [NeZero m] (hd : 0 < d) (hp : p.Prime) (hpd : p.Coprime d)
    (sigma : cyclotomicField m ≃ₐ[ℚ] cyclotomicField m)
    (hu : ZMod.unitsMap (Nat.ordCompl_dvd m p) (exponentEquiv m sigma) = 1) :
    ∃ tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure,
      (∀ x : cyclotomicField m,
        tau (IntermediateField.inclusion (cyclotomicField_le_closure (NeZero.pos m)) x) =
          IntermediateField.inclusion (cyclotomicField_le_closure (NeZero.pos m)) (sigma x)) ∧
      ∀ z : cyclotomicClosure, z ^ d = 1 → tau z = z := by
  obtain ⟨L, hL, hmL, hdL, v, hvm, hvd⟩ :=
    exists_original_local_unit_extension m d p hd hp hpd (exponentEquiv m sigma) hu
  letI : NeZero L := ⟨hL.ne'⟩
  obtain ⟨tau, hext⟩ := exists_cyclotomicClosure_automorphism_extension
    (cyclotomicField_le_closure hL) (automorphism L v)
  have hfix (z : cyclotomicClosure) (hz : z ^ d = 1) : tau z = z := by
    have he := lifted_root_action hdL v 1 (by rw [hvd]; simp) tau hext z hz
    simpa only [pow_one] using he
  let zeta := IsCyclotomicExtension.zeta m ℚ (cyclotomicField m)
  have hzeta : IsPrimitiveRoot zeta m := IsCyclotomicExtension.zeta_spec m ℚ (cyclotomicField m)
  let inc := IntermediateField.inclusion (cyclotomicField_le_closure (NeZero.pos m))
  have hz : (inc zeta) ^ m = 1 := by rw [← map_pow, hzeta.pow_eq_one, map_one]
  have ha := lifted_root_action hmL v (exponentEquiv m sigma : ZMod m).val
    (by rw [hvm, ZMod.natCast_zmod_val]) tau hext (inc zeta) hz
  have hroot : tau (inc zeta) = inc (sigma zeta) := by
    rw [← hzeta.autToPow_spec ℚ sigma, map_pow]
    exact ha
  have heq : tau.toAlgHom.comp inc = inc.comp sigma.toAlgHom := by
    apply (hzeta.powerBasis ℚ).algHom_ext
    rw [IsPrimitiveRoot.powerBasis_gen]
    change tau (inc zeta) = inc (sigma zeta)
    exact hroot
  exact ⟨tau, fun x => DFunLike.congr_fun heq x, hfix⟩

end Feit.E8CubicOriginalFiniteLocalLiftR51
