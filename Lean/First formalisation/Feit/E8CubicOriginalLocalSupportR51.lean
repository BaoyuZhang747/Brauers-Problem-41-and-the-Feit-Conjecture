import Feit.E8CubicOriginalFiniteLocalLiftR51
import Feit.E8CubicOriginalSupportModulusR51

/-! Construct the local residue coordinate used by a supported prime, and
lift the SAME original relative finite automorphism while fixing any
specified finite root order coprime to that prime. No global pure-local
automorphism or nontrivial support witness is postulated. -/
noncomputable section
set_option Elab.async false
namespace Feit.E8CubicOriginalLocalSupportR51
open FiniteCyclotomicExponentTests E8CubicOriginalFiniteLocalLiftR51
  CyclicNormGaloisRestriction

/-- An arbitrary residue unit at p has an actual lift in the original
modulus which is the identity on its entire prime-to-p part. -/
theorem exists_original_pure_prime_unit (m p : ℕ) [NeZero m]
    (hp : p.Prime) (hpm : p ∣ m) (t : (ZMod p)ˣ) :
    ∃ u : (ZMod m)ˣ, ZMod.unitsMap hpm u = t ∧
      ZMod.unitsMap (Nat.ordCompl_dvd m p) u = 1 := by
  let q := p ^ m.factorization p
  let c := ordCompl[p] m
  have hqc : q.Coprime c := (Nat.coprime_ordCompl hp (NeZero.ne m)).pow_left _
  have hmul : q * c = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hpq : p ∣ q := dvd_pow_self p
    (Nat.ne_of_gt (hp.factorization_pos_of_dvd (NeZero.ne m) hpm))
  letI : NeZero q := ⟨(pow_pos hp.pos _).ne'⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hpq t
  let e : (ZMod m)ˣ ≃* (ZMod q)ˣ × (ZMod c)ˣ :=
    (Units.mapEquiv (ZMod.ringEquivCongr hmul.symm).toMulEquiv).trans
      (CyclotomicNormUnit.crtEquiv hqc)
  let u := e.symm (v, 1)
  have hq (w : (ZMod m)ˣ) :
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
  have hc (w : (ZMod m)ˣ) :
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
  have huq : ZMod.unitsMap (Nat.ordProj_dvd m p) u = v := by
    rw [← hq]
    exact congrArg Prod.fst (e.apply_symm_apply (v, 1))
  have huc : ZMod.unitsMap (Nat.ordCompl_dvd m p) u = 1 := by
    rw [← hc]
    exact congrArg Prod.snd (e.apply_symm_apply (v, 1))
  refine ⟨u, ?_, huc⟩
  have he := congrArg (ZMod.unitsMap hpq) huq
  simpa only [← MonoidHom.comp_apply, ZMod.unitsMap_comp, hv] using he

/-- The finite lift remains in the original relative fixing group. This
also gives its literal restriction square, so a residual defined on that
group is evaluated at the same finite automorphism. -/
theorem exists_original_relative_local_lift
    (m d p : ℕ) [NeZero m] (hd : 0 < d) (hp : p.Prime) (hpd : p.Coprime d)
    (K : IntermediateField ℚ ℂ) (hK : K ≤ cyclotomicField m)
    (sigma : (IntermediateField.restrict hK).fixingSubgroup)
    (hu : ZMod.unitsMap (Nat.ordCompl_dvd m p) (exponentEquiv m sigma.val) = 1) :
    ∃ tau : (IntermediateField.restrict
        (hK.trans (cyclotomicField_le_closure (NeZero.pos m)))).fixingSubgroup,
      restriction K (cyclotomicField m) hK
        (cyclotomicField_le_closure (NeZero.pos m)) tau = sigma ∧
      ∀ z : cyclotomicClosure, z ^ d = 1 → tau.val z = z := by
  obtain ⟨tau, hext, hfixd⟩ :=
    exists_original_finite_local_lift m d p hd hp hpd sigma.val hu
  have hfix : tau ∈ (IntermediateField.restrict
      (hK.trans (cyclotomicField_le_closure (NeZero.pos m)))).fixingSubgroup := by
    apply (IntermediateField.mem_fixingSubgroup_iff _ tau).mpr
    intro x hx
    have hxK : (x : ℂ) ∈ K := (IntermediateField.mem_restrict _ x).mp hx
    let y : cyclotomicField m := ⟨x, hK hxK⟩
    have hy : sigma.val y = y := (IntermediateField.mem_fixingSubgroup_iff _ sigma.val).mp
      sigma.property y ((IntermediateField.mem_restrict hK y).mpr hxK)
    exact (hext y).trans (congrArg
      (IntermediateField.inclusion (cyclotomicField_le_closure (NeZero.pos m))) hy)
  refine ⟨⟨tau, hfix⟩, ?_, hfixd⟩
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  apply (IntermediateField.inclusion (cyclotomicField_le_closure (NeZero.pos m))).injective
  exact (restriction_commutes K (cyclotomicField m) hK
    (cyclotomicField_le_closure (NeZero.pos m)) ⟨tau, hfix⟩ x).trans (hext x)

end Feit.E8CubicOriginalLocalSupportR51
