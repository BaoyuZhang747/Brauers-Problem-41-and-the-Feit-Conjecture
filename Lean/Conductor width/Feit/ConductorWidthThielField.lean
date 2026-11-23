import Feit.ConductorWidthThielAddChar
import Feit.ConductorWidthThielDual

/-! The full field of the literal A-indexed Thiel ordinary character.
The Fourier average of its actual values recovers the primitive root;
full field equality is proved here, not supplied as a model input. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidth.Thiel
open Monomial

variable (m : ℕ) [NeZero m]
local instance fieldIndexFintype : Fintype (Index m) := Fintype.ofFinite _
local instance fieldSignFintype : Fintype (Sign m) := Fintype.ofFinite _

theorem phase_one : phase m 1 = ((coefficient m (cyclotomicRoot m) : ℂˣ) : ℂ) := by
  have hp : cyclotomicRoot m ^ m = 1 := by
    apply rootsOfUnity.coe_injective
    exact (cyclotomicRoot_primitive m).pow_eq_one
  have h := AddChar.zmodChar_apply' (ζ := cyclotomicRoot m) hp 1
  have hc : cyclicAddChar m 1 = cyclotomicRoot m := by
    simpa only [cyclicAddChar, pow_one, Nat.cast_one] using h
  simp only [phase, hc]

theorem quadraticSign_mem_bot (δ : QuadraticSigns) :
    ((δ : ℂˣ) : ℂ) ∈ (⊥ : IntermediateField ℚ ℂ) := by
  have hd : ((δ : ℂˣ) : ℂ) ^ 2 = 1 := (mem_rootsOfUnity' 2 δ.val).mp δ.property
  rcases sq_eq_one_iff.mp hd with hd | hd
  · rw [hd]; exact one_mem _
  · rw [hd]; exact neg_mem (one_mem _)

theorem fourier_mem_cyclotomic (k : ZMod m) (ε : Sign m) :
    fourier m k ε ∈ cyclotomicField m := by
  apply sum_mem
  intro a _
  exact mul_mem (phase_mem m _)
    ((bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ cyclotomicField m)
      (quadraticSign_mem_bot (ε a)))

theorem ordinary_field_le_cyclotomic :
    characterField (ordinary m).character ≤ cyclotomicField m := by
  apply characterField_le_iff.mpr
  intro g
  rcases all_values m g with hg | ⟨δ, k, ε, hg⟩
  · rw [hg]; exact zero_mem _
  · rw [hg]
    exact mul_mem ((bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ cyclotomicField m)
      (quadraticSign_mem_bot δ)) (fourier_mem_cyclotomic m k ε)

/-- Fourier inversion at the identity element of A, for the exact sign
family occurring in the literal ordinary character. -/
theorem sum_fourier (k : ZMod m) :
    (∑ ε : Sign m, fourier m k ε) = (Nat.card (Index m) : ℂ) * phase m k := by
  calc
    _ = ∑ a : Index m, phase m (k * (a.val : ZMod m)) *
        ∑ ε : Sign m, ((ε a : ℂˣ) : ℂ) := by
      simp only [fourier]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact (Finset.mul_sum _ _ _).symm
    _ = _ := by
      simp only [sum_signs, mul_ite, mul_zero]
      simp [mul_comm]

theorem phase_mem_ordinary_field (k : ZMod m) :
    phase m k ∈ characterField (ordinary m).character := by
  have hs : (∑ ε : Sign m, fourier m k ε) ∈ characterField (ordinary m).character := by
    apply sum_mem
    intro ε _
    rw [← ordinary_value]
    exact mem_characterField (ordinary m).character _
  have hc : (Nat.card (Index m) : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := Index m)).ne'
  have he : phase m k = (∑ ε : Sign m, fourier m k ε) / (Nat.card (Index m) : ℂ) := by
    rw [sum_fourier]
    exact (mul_div_cancel_left₀ _ hc).symm
  rw [he]
  exact div_mem hs (natCast_mem _ _)

theorem ordinary_characterField :
    characterField (ordinary m).character = cyclotomicField m := by
  apply le_antisymm (ordinary_field_le_cyclotomic m)
  rw [cyclotomicField_eq_adjoin_primitiveRoot (NeZero.pos m) (cyclotomicRoot_primitive m)]
  apply IntermediateField.adjoin_le_iff.mpr
  apply Set.singleton_subset_iff.mpr
  rw [← phase_one]
  exact phase_mem_ordinary_field m 1

end Feit.ConductorWidth.Thiel
