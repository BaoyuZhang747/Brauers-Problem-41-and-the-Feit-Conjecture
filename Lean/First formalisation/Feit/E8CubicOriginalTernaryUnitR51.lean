import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.NormNum

/-! The literal last ternary unit used by the original same-alpha conductor
argument. The finite cyclotomic lift and nonzero-value argument are separate. -/
namespace Feit.E8CubicOriginalTernaryUnitR51

theorem exists_original_last_ternary_unit (a : ℕ) (ha : 0 < a) :
    ∃ u : (ZMod (3 ^ (a + 1)))ˣ,
      (u : ZMod (3 ^ (a + 1))) = ((1 + 3 ^ a : ℕ) : ZMod (3 ^ (a + 1))) ∧
      ZMod.unitsMap (pow_dvd_pow 3 (Nat.le_succ a)) u = 1 := by
  have hpow : 3 ∣ 3 ^ a := dvd_pow_self 3 (Nat.ne_of_gt ha)
  have hc : (1 + 3 ^ a).Coprime 3 := by
    apply Nat.Coprime.symm
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro hd
    have hone : 3 ∣ 1 := (Nat.dvd_add_iff_left hpow).mpr hd
    norm_num at hone
  let hc' : (1 + 3 ^ a).Coprime (3 ^ (a + 1)) := hc.pow_right (a + 1)
  refine ⟨ZMod.unitOfCoprime (1 + 3 ^ a) hc', rfl, ?_⟩
  apply Units.ext
  rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime,
    ZMod.cast_natCast (pow_dvd_pow 3 (Nat.le_succ a))]
  simp

end Feit.E8CubicOriginalTernaryUnitR51
