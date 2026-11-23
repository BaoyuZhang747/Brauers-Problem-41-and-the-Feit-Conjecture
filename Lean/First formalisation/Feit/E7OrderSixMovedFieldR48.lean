import Feit.E7OrderSixMovedJordanR48

/-! The original faithful order-six parent's K-valuedness, with
K=Q(zeta_lcm(12,2^(r+1))). The same chosen Jordan exponent acts on the
specified primitive root. An automorphism fixing K therefore returns the
actual lifted parameter, and rational unipotent labels return the same
character. The exponent/root compatibility is the precise published
Jordan-power application input; no character-field outcome is supplied. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E7OrderSixMovedFieldR48
open E7D4OriginalSelectedJordanR45

variable {C D U W I : Type*} {H : Type}
  [CommGroup C] [Group D] [Group H] [Finite H]
  [Group U] [Finite U] [Group W]
  (iota : C →* D) (sigma : MulAut C) (F : MulAut D)
  (hcentral : ∀ c d, Commute (iota c) d)
  (t : C) (y : D) (hy12 : y ^ 12 = 1)
  (M : Subgroup H) [M.Normal]
  (J : JordanSource (U := U) (W := W) (I := I) iota sigma F (iota t * y) M)

include hcentral hy12 in
theorem original_parameter_period (r : ℕ) (ht : t ^ (2 ^ (r+1)) = 1) :
    (iota t * y) ^ (Nat.lcm 12 (2 ^ (r+1))) = 1 := by
  have htB : t ^ (Nat.lcm 12 (2 ^ (r+1))) = 1 := by
    obtain ⟨k,hk⟩ := Nat.dvd_lcm_right 12 (2 ^ (r+1))
    rw [hk,pow_mul,ht,one_pow]
  have hyB : y ^ (Nat.lcm 12 (2 ^ (r+1))) = 1 := by
    obtain ⟨k,hk⟩ := Nat.dvd_lcm_left 12 (2 ^ (r+1))
    rw [hk,pow_mul,hy12,one_pow]
  rw [(hcentral t y).mul_pow,← map_pow,htB,hyB,map_one,mul_one]

include hcentral hy12 in
theorem original_moved_field_bound (r : ℕ) (ht : t ^ (2 ^ (r+1)) = 1)
    (xi : cyclotomicClosure) (hxi : IsPrimitiveRoot xi (Nat.lcm 12 (2 ^ (r+1))))
    (hExponent : ∀ gamma : Gamma, gamma xi = xi ^ (2 * J.oddExponent gamma + 1))
    (label : I) :
    (J.character (iota t * y) label).field ≤ cyclotomicField (Nat.lcm 12 (2 ^ (r+1))) := by
  let b := Nat.lcm 12 (2 ^ (r+1))
  have hb : 0 < b := Nat.lcm_pos (by decide) (by positivity)
  letI : NeZero b := ⟨Nat.ne_of_gt hb⟩
  letI : NumberField (cyclotomicField b) := ⟨⟩
  have hs : (iota t * y) ^ b = 1 := original_parameter_period iota hcentral t y hy12 r ht
  have hxiK : (xi : ℂ) ∈ cyclotomicField b :=
    mem_cyclotomicField_of_pow_eq_one (by
      simpa only [IntermediateField.coe_pow,OneMemClass.coe_one] using
        congrArg (fun x : cyclotomicClosure => (x : ℂ)) hxi.pow_eq_one)
  let chi := J.character (iota t * y) label
  have hf : characterField (chi : H → ℂ) ≤ cyclotomicClosure := by
    apply characterField_le_iff.mpr
    intro h
    simpa only [Irr.closureValue_coe] using (chi.closureValue h).property
  apply CanonicalExtensionField.characterField_le_of_numberField_fixed
    (chi : H → ℂ) (cyclotomicField b) (cyclotomicField_le_closure hb) hf
  intro gamma h
  have hfix : gamma.val xi = xi :=
    (IntermediateField.mem_fixingSubgroup_iff _ gamma.val).mp gamma.property xi
      ((IntermediateField.mem_restrict _ xi).mpr hxiK)
  let n := 2 * J.oddExponent gamma.val + 1
  have hpow : xi ^ n = xi ^ 1 := (hExponent gamma.val).symm.trans
    (hfix.trans (pow_one xi).symm)
  rw [pow_eq_pow_mod n hxi.pow_eq_one,pow_eq_pow_mod 1 hxi.pow_eq_one] at hpow
  have hmod : n % b = 1 % b := hxi.pow_inj (Nat.mod_lt _ hb) (Nat.mod_lt _ hb) hpow
  have hparameter : (iota t * y) ^ n = iota t * y := by
    rw [pow_eq_pow_mod n hs,hmod,← pow_eq_pow_mod 1 hs,pow_one]
  have he : characterInField (chi : H → ℂ) hf h = chi.closureValue h := by
    apply Subtype.ext
    exact (Irr.closureValue_coe chi h).symm
  rw [he]
  apply Subtype.ext
  change (gamma.val ((J.character (iota t * y) label).closureValue h) : ℂ) = _
  rw [J.power_character,coefficient_label_fixed iota sigma F (iota t * y) M J gamma.val label]
  change J.character ((iota t * y) ^ n) label h = _
  rw [hparameter]
  exact (Irr.closureValue_coe chi h).symm

end Feit.E7OrderSixMovedFieldR48
