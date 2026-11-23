import Feit.CyclotomicStandardRoots
import Feit.FaithfulCyclicCharacterExtensionR12
import Mathlib.Tactic.Convert
import Lean.Elab.Tactic.Omega

/-! The original Ree cubic phase is selected before either extension.
The same sixth root gives a primitive 6r-th root, an even change of cyclic
generator, and a faithful line with the prescribed value on the fixed C3.
No Lang witness, character extension or common return is an input here. -/
noncomputable section
namespace Feit.ReeCubicPhaseR37

/-- Lift the prescribed primitive sixth root without changing that value. -/
theorem compatible_six_root (r : ℕ) (hr : 0 < r)
    (xi : cyclotomicClosureˣ) (hxi : IsPrimitiveRoot xi 6) :
    ∃ alpha : cyclotomicClosureˣ,
      IsPrimitiveRoot alpha (6 * r) ∧ alpha ^ r = xi := by
  letI : NeZero (6 * r) := ⟨by omega⟩
  have hz0 := CanonicalCyclicExtension.primitiveRoot_isPrimitive (6 * r)
  let z : cyclotomicClosureˣ := Units.mk0
    (CanonicalCyclicExtension.primitiveRoot (6 * r)) (hz0.ne_zero (by omega))
  have hz : IsPrimitiveRoot z (6 * r) := IsPrimitiveRoot.coe_units_iff.mp hz0
  have hzr : IsPrimitiveRoot (z ^ r) 6 := hz.pow (by omega) (by omega)
  obtain ⟨j, _, hj, he⟩ := hzr.isPrimitiveRoot_iff'.mp hxi
  obtain ⟨k, hk, hkj⟩ := FaithfulCyclicCharacterExtensionR12.coprime_lift
    (show 6 ∣ 6 * r from dvd_mul_right 6 r) j hj
  refine ⟨z ^ k, hz.pow_of_coprime k hk, ?_⟩
  rw [pow_right_comm]
  apply Eq.trans _ he
  apply (hzr.isOfFinOrder (by decide)).pow_eq_pow_iff_modEq.mpr
  simpa only [← hzr.eq_orderOf] using hkj

private theorem exists_index (r : ℕ) (hodd : Odd r) :
    ∃ w : ℕ, (4 * w = 1 + 3 * r ∨ 4 * w = 1 + 9 * r) ∧
      w.Coprime (3 * r) := by
  have hm : r % 4 = 1 ∨ r % 4 = 3 := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rcases hm with hm | hm
  · let w := (3 * r + 1) / 4
    have hw : 4 * w = 1 + 3 * r := by dsimp [w]; omega
    have hc : (4 * w).Coprime (3 * r) := by rw [hw]; simp
    exact ⟨w, Or.inl hw, hc.of_dvd_left ⟨4, by omega⟩⟩
  · let w := (9 * r + 1) / 4
    have hw : 4 * w = 1 + 9 * r := by dsimp [w]; omega
    have hc : (4 * w).Coprime (3 * r) := by
      rw [hw]
      convert (Nat.coprime_add_mul_right_left 1 (3 * r) 3).mpr
        (by simp) using 1 <;> omega
    exact ⟨w, Or.inr hw, hc.of_dvd_left ⟨4, by omega⟩⟩

/-- The same alpha and the same odd-order gamma supply the manuscript's
even v, gamma = (gamma²)^v, and primitive beta = alpha^v. -/
theorem same_gamma_and_phase {G : Type*} [Monoid G]
    (r : ℕ) (hr : 0 < r) (hodd : Odd r) (gamma : G) (hg : gamma ^ r = 1)
    (alpha : cyclotomicClosureˣ) (halpha : IsPrimitiveRoot alpha (6 * r)) :
    ∃ v : ℕ, Even v ∧ (gamma ^ 2) ^ v = gamma ∧
      IsPrimitiveRoot (alpha ^ v) (3 * r) ∧
      IsPrimitiveRoot ((alpha ^ v) ^ r) 3 := by
  obtain ⟨w, hw, hcop⟩ := exists_index r hodd
  have hp : IsPrimitiveRoot (alpha ^ (2 * w)) (3 * r) := by
    rw [pow_mul]
    exact (halpha.pow (by omega) (by omega)).pow_of_coprime w hcop
  refine ⟨2 * w, ⟨w, by omega⟩, ?_, hp, hp.pow (by omega) (by omega)⟩
  rw [← pow_mul]
  have htwo : 2 * (2 * w) = 4 * w := by omega
  rw [htwo]
  rcases hw with hw | hw
  · rw [hw, pow_add, pow_one, Nat.mul_comm 3 r, pow_mul, hg, one_pow, mul_one]
  · rw [hw, pow_add, pow_one, Nat.mul_comm 9 r, pow_mul, hg, one_pow, mul_one]

/-- The generator of the original C3 is retained literally. In the Ree
application it is z inverse, and zeta is the same beta raised to r. -/
theorem prescribed_three_line {G : Type*} [Group G]
    (g : G) (hg : ∀ x, x ∈ Subgroup.zpowers g) (horder : orderOf g = 3)
    (zeta : ℂˣ) (hzeta : IsPrimitiveRoot (zeta : ℂ) 3) :
    ∃ lambda : G →* ℂˣ, Function.Injective lambda ∧ lambda g = zeta ∧
      characterField (fun x => (lambda x : ℂ)) = cyclotomicField 3 := by
  let lambda := CyclicCarrierValueField.cyclicLine g hg zeta hzeta horder
  have hgen : lambda g = zeta := CyclicCarrierValueField.cyclicLine_generator
    g hg zeta hzeta horder
  have hinj : Function.Injective lambda := by
    apply (MonoidHom.ker_eq_bot_iff lambda).mp
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hz : zeta ^ k = 1 := by
      have h := MonoidHom.mem_ker.mp hx
      rw [← hk, map_zpow, hgen] at h
      exact h
    have hd : (3 : ℤ) ∣ k :=
      ((IsPrimitiveRoot.coe_units_iff.mp hzeta).zpow_eq_one_iff_dvd k).mp hz
    rw [← hk]
    apply orderOf_dvd_iff_zpow_eq_one.mp
    simpa only [horder, Nat.cast_ofNat] using hd
  exact ⟨lambda, hinj, hgen,
    CyclicCarrierValueField.cyclicLine_field g hg (by decide) zeta hzeta horder⟩

end Feit.ReeCubicPhaseR37
