import Feit.CyclotomicKummerCocycle

/-! The prescribed root and its quotient line for Corollary 4.13.
The coefficient-field application supplies fixedness through its actual local
restriction. The cyclic generator retains its original order. -/
noncomputable section

namespace Feit.SameRootCyclotomicLineR29

set_option Elab.async false

open CyclotomicKummerCocycle

/-- A root of a root of unity lies in the literal cyclotomic closure. -/
theorem same_root_mem (alpha xi : ℂ) (f m : ℕ) (hf : 0 < f) (hm : 0 < m)
    (halpha : alpha ^ f = xi) (hxi : xi ^ m = 1) :
    alpha ∈ cyclotomicClosure := by
  have hpow : alpha ^ (f * m) = 1 := by rw [pow_mul, halpha, hxi]
  exact cyclotomicField_le_closure (Nat.mul_pos hf hm)
    (mem_cyclotomicField_of_pow_eq_one hpow)

/-- The resulting unit has exactly the prescribed complex value. -/
theorem exists_same_root_unit (alpha xi : ℂ) (f m : ℕ) (hf : 0 < f) (hm : 0 < m)
    (halpha : alpha ^ f = xi) (hxi : xi ^ m = 1) :
    ∃ t : cyclotomicClosureˣ, ((t : cyclotomicClosure) : ℂ) = alpha := by
  have hpow : alpha ^ (f * m) = 1 := by rw [pow_mul, halpha, hxi]
  have ha : alpha ≠ 0 := by
    intro hzero
    have hbad : (0 : ℂ) = 1 := by
      simpa only [hzero, zero_pow (Nat.mul_pos hf hm).ne'] using hpow
    exact zero_ne_one hbad
  let z : cyclotomicClosure := ⟨alpha, same_root_mem alpha xi f m hf hm halpha hxi⟩
  have hz : z ≠ 0 := by
    intro hzero
    exact ha (congrArg (fun x : cyclotomicClosure => (x : ℂ)) hzero)
  exact ⟨Units.mk0 z hz, rfl⟩

/-- Fixedness of the power suffices; the coefficient field need not lie in Qab. -/
theorem ratio_pow_of_fixed (t : cyclotomicClosureˣ)
    (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure) (f : ℕ)
    (hfix : tau ((t : cyclotomicClosure) ^ f) = (t : cyclotomicClosure) ^ f) :
    ratio t tau ^ f = 1 := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, ratio_val, Units.val_one]
  rw [div_pow, ← map_pow, hfix, div_self (pow_ne_zero _ t.ne_zero)]

/-- The actual cyclic quotient line with values already in Qab. -/
def quotientLine {E : Type*} [Group E] {g : E}
    (hg : ∀ x : E, x ∈ Subgroup.zpowers g) (f : ℕ) (horder : orderOf g = f)
    (t : cyclotomicClosureˣ) (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : tau ((t : cyclotomicClosure) ^ f) = (t : cyclotomicClosure) ^ f) :
    E →* cyclotomicClosureˣ :=
  monoidHomOfForallMemZpowers hg (g' := ratio t tau) (by
    rw [horder]
    exact orderOf_dvd_of_pow_eq_one (ratio_pow_of_fixed t tau f hfix))

theorem quotientLine_generator {E : Type*} [Group E] {g : E}
    (hg : ∀ x : E, x ∈ Subgroup.zpowers g) (f : ℕ) (horder : orderOf g = f)
    (t : cyclotomicClosureˣ) (tau : cyclotomicClosure ≃ₐ[ℚ] cyclotomicClosure)
    (hfix : tau ((t : cyclotomicClosure) ^ f) = (t : cyclotomicClosure) ^ f) :
    quotientLine hg f horder t tau hfix g = ratio t tau :=
  monoidHomOfForallMemZpowers_apply_gen hg _

#check same_root_mem
#check exists_same_root_unit
#check ratio_pow_of_fixed
#check quotientLine
#check quotientLine_generator

end Feit.SameRootCyclotomicLineR29
