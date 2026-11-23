import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Basic

/-! The original unitary order-five positive representative has square one.
The Weyl action commutes with the field action. Its product with the field
action fixes the SAME cuspidal label, while the square field action fixes
that label. Therefore u^2 fixes the label. Positive-chamber uniqueness in
its actual Weyl stabilizer forces u^2=1. The universal chamber fact is an
independent root-system input, not the desired period of the chosen u. -/
namespace Feit.E8FiveOriginalPositiveInvolutionR51

variable {N C : Type*} [Group N]

theorem original_weyl_square_fixes
    (a : N →* Equiv.Perm C) (sigma : Equiv.Perm C) (label : C) (u : N)
    (hcommute : ∀ x, sigma (a u x) = a u (sigma x))
    (hpair : a u (sigma label) = label)
    (hfieldSquare : sigma (sigma label) = label) :
    a (u ^ 2) label = label := by
  have hu : a u label = sigma label := by
    have h := congrArg sigma hpair
    rw [hcommute, hfieldSquare] at h
    exact h
  rw [map_pow, pow_two, Equiv.Perm.mul_apply, hu, hpair]

theorem original_positive_involution
    (a : N →* Equiv.Perm C) (sigma : Equiv.Perm C) (label : C)
    (positive : Subgroup N)
    (hchamber : ∀ w ∈ positive, a w label = label → w = 1)
    (u : N) (hu : u ∈ positive)
    (hcommute : ∀ x, sigma (a u x) = a u (sigma x))
    (hpair : a u (sigma label) = label)
    (hfieldSquare : sigma (sigma label) = label) : u ^ 2 = 1 :=
  hchamber (u ^ 2) (positive.pow_mem hu 2)
    (original_weyl_square_fixes a sigma label u hcommute hpair hfieldSquare)

theorem original_positive_even_period
    (a : N →* Equiv.Perm C) (sigma : Equiv.Perm C) (label : C)
    (positive : Subgroup N)
    (hchamber : ∀ w ∈ positive, a w label = label → w = 1)
    (u : N) (hu : u ∈ positive)
    (hcommute : ∀ x, sigma (a u x) = a u (sigma x))
    (hpair : a u (sigma label) = label)
    (hfieldSquare : sigma (sigma label) = label)
    (f : ℕ) (heven : 2 ∣ f) : u ^ f = 1 := by
  obtain ⟨k, rfl⟩ := heven
  rw [pow_mul, original_positive_involution a sigma label positive hchamber
    u hu hcommute hpair hfieldSquare, one_pow]

end Feit.E8FiveOriginalPositiveInvolutionR51
