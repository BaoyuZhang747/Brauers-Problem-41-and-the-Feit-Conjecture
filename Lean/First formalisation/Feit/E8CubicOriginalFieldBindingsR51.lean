import Feit.E8CubicOriginalCoprimeUpperR51
import Feit.FiniteCyclotomicExponentTests
import Feit.CanonicalCyclicExtension

/-! The original Fc = Q(zeta3) bindings for cubic normalization.
Oddness excludes all unwanted prime roots, using the already proved
cyclotomic intersection argument. A finite cyclotomic exponent-four
automorphism is lifted to the actual closure and proved to fix Fc.
Its action is simultaneous on every root of the prescribed 3-power order;
no normalized character or desired coefficient-return outcome is assumed. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalFieldBindingsR51

theorem original_odd_root_exclusion {n : ℕ} (hodd : Odd n) :
    ∀ p : ℕ, p.Prime → p ∣ n → p ≠ 3 →
      ∀ z : ℂ, IsPrimitiveRoot z p → z ∉ cyclotomicField 3 := by
  intro p hp hpd hp3 z hz
  exact E8CubicOriginalCoprimeUpperR51.original_prime_root_exclusion hp
    (fun he => hodd.not_two_dvd_nat (he ▸ hpd)) hp3 hz

/-- The same closure automorphism supplies the exponent-four phase input
for any chosen primitive root of order 3^(a+1). -/
theorem exists_original_four_action (a : ℕ) :
    ∃ tau : (IntermediateField.restrict
        (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
      ∀ z : cyclotomicClosure, z ^ (3 ^ (a + 1)) = 1 → tau.val z = z ^ 4 := by
  let m := 3 ^ (a + 1)
  have hm : 0 < m := pow_pos (by decide) _
  letI : NeZero m := ⟨hm.ne'⟩
  have hcop : Nat.Coprime 4 m := (by decide : Nat.Coprime 4 3).pow_right _
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime 4 hcop
  let sigma := FiniteCyclotomicExponentTests.automorphism m u
  have hsigma (x : cyclotomicField m) (hx : x ^ m = 1) : sigma x = x ^ 4 := by
    rw [FiniteCyclotomicExponentTests.automorphism_root m u x hx]
    apply pow_eq_pow_of_modEq _ hx
    change (u : ZMod m).val % m = 4 % m
    simp only [u, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_mod]
  obtain ⟨tau, hext⟩ := exists_cyclotomicClosure_automorphism_extension
    (cyclotomicField_le_closure hm) sigma
  have haction (z : cyclotomicClosure) (hz : z ^ m = 1) : tau z = z ^ 4 := by
    have hzC : (z : ℂ) ^ m = 1 := congrArg (fun x : cyclotomicClosure => (x : ℂ)) hz
    let x : cyclotomicField m := ⟨z, mem_cyclotomicField_of_pow_eq_one hzC⟩
    have hx : x ^ m = 1 := Subtype.ext hzC
    have he := hext x
    rw [hsigma x hx] at he
    exact he
  let xi := CanonicalCyclicExtension.primitiveRoot 3
  have hxi : IsPrimitiveRoot xi 3 := CanonicalCyclicExtension.primitiveRoot_isPrimitive 3
  have hxiM : xi ^ m = 1 := by
    change xi ^ (3 ^ (a + 1)) = 1
    rw [pow_succ, Nat.mul_comm (3 ^ a) 3, pow_mul, hxi.pow_eq_one, one_pow]
  have hfixxi : tau xi = xi := by
    rw [haction xi hxiM]
    calc
      xi ^ 4 = xi ^ 3 * xi := by rw [show 4 = 3 + 1 from rfl, pow_succ]
      _ = xi := by rw [hxi.pow_eq_one, one_mul]
  have hrelative : IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3)) =
        IntermediateField.adjoin ℚ {xi} := by
    apply IntermediateField.lift_injective cyclotomicClosure
    rw [IntermediateField.lift_restrict, IntermediateField.lift_adjoin_simple]
    exact cyclotomicField_eq_adjoin_primitiveRoot (by decide)
      (hxi.map_of_injective (f := cyclotomicClosure.subtype) Subtype.val_injective)
  have hfix : tau ∈ (IntermediateField.restrict
      (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff, hrelative]
    apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ tau).mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact hfixxi
  exact ⟨⟨tau, hfix⟩, haction⟩

end Feit.E8CubicOriginalFieldBindingsR51
