import Feit.E8CubicOriginalFieldBindingsR51
import Feit.E8CubicTernaryUnitKernelR51
import Feit.CyclotomicNormCRT

/-! The pure three-primary lift is chosen in the common finite ambient
BEFORE applying the same-X phase theorem. The exact finite exponent is
(4,1) under the literal CRT equivalence. The extension to the closure keeps
this action, so the later residual is not tested on an unrelated lift. -/
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace Feit.E8CubicOriginalPureFourR51
open E8CubicTernaryUnitKernelR51 FiniteCyclotomicExponentTests

def pureUnit (a n : ℕ) (hcop : Nat.Coprime 3 n) :
    (ZMod (3 ^ (a + 1) * n))ˣ :=
  (CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).symm (four a, 1)

theorem pureUnit_left (a n : ℕ) (hcop : Nat.Coprime 3 n) :
    ZMod.unitsMap (dvd_mul_right (3 ^ (a + 1)) n) (pureUnit a n hcop) = four a := by
  rw [← CyclotomicNormUnit.crtEquiv_fst (hcop.pow_left (a + 1))]
  exact congrArg Prod.fst
    ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).apply_symm_apply _)

theorem pureUnit_right (a n : ℕ) (hcop : Nat.Coprime 3 n) :
    ZMod.unitsMap (dvd_mul_left n (3 ^ (a + 1))) (pureUnit a n hcop) = 1 := by
  rw [← CyclotomicNormUnit.crtEquiv_snd (hcop.pow_left (a + 1))]
  exact congrArg Prod.snd
    ((CyclotomicNormUnit.crtEquiv (hcop.pow_left (a + 1))).apply_symm_apply _)

/-- Exact reduction of the original finite exponent controls every root
of the corresponding divisor order after the actual closure lift. -/
theorem lifted_root_action {m d : ℕ} [NeZero m] (hd : d ∣ m)
    (u : (ZMod m)ˣ) (k : ℕ)
    (hu : (ZMod.unitsMap hd u : ZMod d) = (k : ZMod d))
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hext : ∀ x : cyclotomicField m,
      tau (IntermediateField.inclusion (cyclotomicField_le_closure (NeZero.pos m)) x) =
        IntermediateField.inclusion (cyclotomicField_le_closure (NeZero.pos m))
          (automorphism m u x))
    (z : cyclotomicClosure) (hz : z ^ d = 1) : tau z = z ^ k := by
  have hzm : z ^ m = 1 := by
    obtain ⟨t, rfl⟩ := hd
    rw [pow_mul, hz, one_pow]
  have hzC : (z : ℂ) ^ m = 1 := congrArg (fun x : cyclotomicClosure => (x : ℂ)) hzm
  let x : cyclotomicField m := ⟨z, mem_cyclotomicField_of_pow_eq_one hzC⟩
  have hx : x ^ m = 1 := Subtype.ext hzC
  have he := hext x
  rw [automorphism_root m u x hx] at he
  change tau z = z ^ (u : ZMod m).val at he
  refine he.trans (pow_eq_pow_of_modEq ?_ hz)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [ZMod.natCast_val]
  exact hu

theorem exists_original_pure_four_action (a n : ℕ) [NeZero n]
    (hcop : Nat.Coprime 3 n) :
    ∃ tau : (IntermediateField.restrict
        (cyclotomicField_le_closure (by decide : 0 < 3))).fixingSubgroup,
      (∀ x : cyclotomicField (3 ^ (a + 1) * n),
        tau.val (IntermediateField.inclusion
          (cyclotomicField_le_closure (Nat.mul_pos (pow_pos (by decide : 0 < 3) _) (NeZero.pos n))) x) =
        IntermediateField.inclusion (cyclotomicField_le_closure (Nat.mul_pos (pow_pos (by decide : 0 < 3) _) (NeZero.pos n)))
          (automorphism (3 ^ (a + 1) * n) (pureUnit a n hcop) x)) ∧
      (∀ z : cyclotomicClosure, z ^ (3 ^ (a + 1)) = 1 → tau.val z = z ^ 4) ∧
      (∀ z : cyclotomicClosure, z ^ n = 1 → tau.val z = z) := by
  let m := 3 ^ (a + 1) * n
  have hm : 0 < m := Nat.mul_pos (pow_pos (by decide : 0 < 3) _) (NeZero.pos n)
  let u := pureUnit a n hcop
  obtain ⟨tau, hext⟩ := exists_cyclotomicClosure_automorphism_extension
    (cyclotomicField_le_closure hm) (automorphism m u)
  have hleft (z : cyclotomicClosure) (hz : z ^ (3 ^ (a + 1)) = 1) :
      tau z = z ^ 4 :=
    lifted_root_action (dvd_mul_right (3 ^ (a + 1)) n) u 4
      (by rw [pureUnit_left]; rfl) tau hext z hz
  have hright (z : cyclotomicClosure) (hz : z ^ n = 1) : tau z = z := by
    have he := lifted_root_action (dvd_mul_left n (3 ^ (a + 1))) u 1
      (by rw [pureUnit_right]; simp) tau hext z hz
    simpa only [pow_one] using he
  let xi := CanonicalCyclicExtension.primitiveRoot 3
  have hxi : IsPrimitiveRoot xi 3 := CanonicalCyclicExtension.primitiveRoot_isPrimitive 3
  have hxiM : xi ^ (3 ^ (a + 1)) = 1 := by
    rw [pow_succ, Nat.mul_comm (3 ^ a) 3, pow_mul, hxi.pow_eq_one, one_pow]
  have hfixxi : tau xi = xi := by
    rw [hleft xi hxiM]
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
  exact ⟨⟨tau, hfix⟩, hext, hleft, hright⟩

end Feit.E8CubicOriginalPureFourR51
