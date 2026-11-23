import Feit.CyclotomicNormGalois
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! The actual cyclic higher-unit Galois groups above Q(zeta_8) and
Q(zeta_3), as used by `exc:e7-two-prime-carrier`. The dyadic group uses the
already constructed cyclotomic generator; the ternary group embeds in the
actual cyclic unit group modulo a power of three. -/

noncomputable section
namespace Feit.CyclotomicPrimaryLayerCyclicity

theorem two_base_dvd (d : ℕ) : 8 ∣ 2 ^ (d + 3) := by
  change 2 ^ 3 ∣ 2 ^ (d + 3)
  exact pow_dvd_pow 2 (by omega)

theorem three_base_dvd (d : ℕ) : 3 ∣ 3 ^ (d + 1) :=
  dvd_pow_self 3 (by omega)

theorem two_index_eq (d : ℕ) : 8 * 2 ^ d * 1 = 2 ^ (d + 3) := by
  simp [pow_add, mul_comm]

theorem two_layer_isCyclic (d : ℕ) :
    IsCyclic (CyclotomicNormUnit.relativeField 8 1 d).fixingSubgroup := by
  exact CyclotomicNormUnit.relativeField_isCyclic (a := d) (B := 8) (p := 1)
    (by decide : 4 ∣ 8) (by decide : Odd 1) (by decide : Nat.Coprime 8 1)

theorem three_layer_isCyclic (d : ℕ) :
    IsCyclic (IntermediateField.restrict
      (cyclotomicField_le_of_dvd (three_base_dvd d))).fixingSubgroup := by
  letI : IsCyclic (ZMod (3 ^ (d + 1)))ˣ :=
    ZMod.isCyclic_units_of_prime_pow 3 (by decide) (by decide) (d + 1)
  let e : Gal(cyclotomicField (3 ^ (d + 1))/ℚ) ≃* (ZMod (3 ^ (d + 1)))ˣ :=
    IsCyclotomicExtension.autEquivPow (n := 3 ^ (d + 1))
      (cyclotomicField (3 ^ (d + 1)))
      (Polynomial.cyclotomic.irreducible_rat (by positivity))
  let hgal : IsCyclic Gal(cyclotomicField (3 ^ (d + 1))/ℚ) :=
    isCyclic_of_injective e.toMonoidHom e.injective
  exact @Subgroup.isCyclic Gal(cyclotomicField (3 ^ (d + 1))/ℚ) _ hgal _

end Feit.CyclotomicPrimaryLayerCyclicity
