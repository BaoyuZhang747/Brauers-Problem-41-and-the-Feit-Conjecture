import Feit.PrimePowerUnitGroups
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! The literal unit 4 generates the kernel of reduction modulo 3.
This is the precise finite-unit input for the cubic conductor argument.
The prime-power kernel cardinality is reused from the existing formalisation. -/
set_option Elab.async false
namespace Feit.E8CubicTernaryUnitKernelR51

def four (a : ℕ) : (ZMod (3 ^ (a + 1)))ˣ :=
  ZMod.unitOfCoprime 4 ((by decide : Nat.Coprime 4 3).pow_right (a + 1))

theorem four_order (a : ℕ) : orderOf (four a) = 3 ^ a := by
  rw [← orderOf_injective _ Units.coeHom_injective (four a), Units.coeHom_apply]
  have h := ZMod.orderOf_one_add_prime Nat.prime_three (by decide) a
  norm_num only [Nat.cast_ofNat] at h
  simpa only [four, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using h

theorem four_reduces_to_one (a : ℕ) :
    ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a)) (four a) = 1 := by
  apply Units.ext
  change (ZMod.castHom (dvd_pow_self 3 (Nat.succ_ne_zero a)) (ZMod 3))
    (4 : ℕ) = 1
  rw [map_natCast]
  decide

theorem reduction_kernel_eq_zpowers_four (a : ℕ) :
    (ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a))).ker =
      Subgroup.zpowers (four a) := by
  letI : NeZero (3 ^ (a + 1)) := ⟨pow_ne_zero _ (by decide)⟩
  symm
  apply Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr (four_reduces_to_one a))
  rw [Nat.card_zpowers, four_order,
    Feit.PrimePowerUnitGroups.prime_reduction_kernel_card Nat.prime_three]

theorem character_trivial_on_reduction_kernel
    (a : ℕ) {H : Type*} [Group H] (b : (ZMod (3 ^ (a + 1)))ˣ →* H)
    (hfour : b (four a) = 1) :
    (ZMod.unitsMap (dvd_pow_self 3 (Nat.succ_ne_zero a))).ker ≤ b.ker := by
  rw [reduction_kernel_eq_zpowers_four]
  exact Subgroup.zpowers_le.mpr hfour

end Feit.E8CubicTernaryUnitKernelR51
