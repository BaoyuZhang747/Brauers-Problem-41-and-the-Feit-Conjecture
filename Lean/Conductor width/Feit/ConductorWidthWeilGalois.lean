import Feit.ConductorWidthWeilSimilitude
import Feit.ConductorWidthGalois

/-! Each complex field automorphism changes the actual central character
by one nonzero prime-field multiplier. The constructed norm similitude
realizes that same change on the full Heisenberg character. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary FiniteAdditiveCharacterFieldR2

variable (q : ℕ) [Fact q.Prime]

theorem primeCharacter_galois (τ : ℂ ≃+* ℂ) :
    ∃ a : (ZMod q)ˣ, ∀ z : ZMod q, τ (primeCharacter q z) = primeCharacter q ((a : ZMod q) * z) := by
  have hp : τ (root q) ^ q = 1 := by rw [← map_pow, (root_primitive q).pow_eq_one, map_one]
  obtain ⟨k, hk, he⟩ := (root_primitive q).eq_pow_of_pow_eq_one hp
  let a : ZMod q := k
  have ha : primeCharacter q a = τ (root q) := by
    rw [primeCharacter_apply]
    change root q ^ (k : ZMod q).val = _
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
    exact he
  have ha0 : a ≠ 0 := by
    intro hz
    have hτ : τ (root q) = 1 := by rw [← ha, hz, AddChar.map_zero_eq_one]
    exact (root_primitive q).ne_one (Fact.out : q.Prime).one_lt
      (τ.injective (hτ.trans τ.map_one.symm))
  refine ⟨Units.mk0 a ha0, fun z => ?_⟩
  rw [primeCharacter_apply, map_pow, ← ha, ← AddChar.map_nsmul_eq_pow]
  congr 1
  simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, Units.val_mk0]
  exact mul_comm _ _

theorem heisenbergCharacter_galois (hq : Admissible q) (τ : ℂ ≃+* ℂ) :
    ∃ a : (ZMod q)ˣ, ∀ h : Heisenberg q,
      τ (heisenbergCharacter q hq h) = heisenbergCharacter q hq (normSimilitude q a h) := by
  obtain ⟨a, ha⟩ := primeCharacter_galois q τ
  refine ⟨a, fun h => ?_⟩
  by_cases hh : h ∈ central q
  · rw [heisenbergCharacter_on_central q hq ⟨h, hh⟩,
      heisenbergCharacter_on_central q hq
        ⟨normSimilitude q a h, (normSimilitude_mem_central q a h).mpr hh⟩,
      map_mul, map_pow, map_natCast, ha]
    rfl
  · rw [heisenbergCharacter_off_central q hq h hh, map_zero,
      heisenbergCharacter_off_central q hq _ ((normSimilitude_mem_central q a h).not.mpr hh)]

end Feit.ConductorWidthWeil
