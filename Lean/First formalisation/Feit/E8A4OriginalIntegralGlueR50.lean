import Feit.E8A4OriginalIsotropicGlueR50
import Feit.TypeA4PairGlueFormR20
import Mathlib.Tactic.LinearCombination

/-! The retained centered-coordinate form on the same A4 pair turns integral
norms into isotropy in its discriminant plane. The original E8 lattice/form
identification and nonzero image remain explicit source attachments. -/
noncomputable section
set_option Elab.async false
open scoped BigOperators
namespace Feit.E8A4OriginalIntegralGlueR50
open TypeADiagonalLatticesR8 TypeA4LatticeDiscriminantR20
open TypeA4LatticeRationalFormR20 TypeA4PairGlueLatticeR20
open TypeA4PairGlueFormR20 E8A4OriginalIsotropicGlueR50

/-- Clearing the actual denominator five gives the discriminant norm equation. -/
theorem original_integral_isotropy (x : WeightPair)
    (hint : ∃ z : ℤ, pairForm x x = (z : ℚ)) :
    (pairDiscriminant x).1 ^ 2 + (pairDiscriminant x).2 ^ 2 = 0 := by
  rcases x with ⟨x₁, x₂⟩
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x₁
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x₂
  obtain ⟨z, hz⟩ := hint
  change form (classOf (Fin 5) a) (classOf (Fin 5) a) +
    form (classOf (Fin 5) b) (classOf (Fin 5) b) = (z : ℚ) at hz
  rw [form_classOf, form_classOf] at hz
  have hq : (((∑ i, a i) ^ 2 + (∑ i, b i) ^ 2 : ℤ) : ℚ) =
      5 * (((∑ i, a i * a i) + (∑ i, b i * b i) - z : ℤ) : ℚ) := by
    push_cast
    linear_combination -5 * hz
  have hi : (∑ i, a i) ^ 2 + (∑ i, b i) ^ 2 =
      5 * ((∑ i, a i * a i) + (∑ i, b i * b i) - z) := by
    exact_mod_cast hq
  change discriminant (classOf (Fin 5) a) ^ 2 +
    discriminant (classOf (Fin 5) b) ^ 2 = 0
  rw [discriminant_classOf, discriminant_classOf]
  rw [← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mpr
    ⟨(∑ i, a i * a i) + (∑ i, b i * b i) - z, hi⟩

/-- An integral original overlattice with nonzero discriminant image has
one of the two literal glue preimages. No slope or isotropy outcome is supplied. -/
theorem original_integral_lattice_preimage (L : AddSubgroup WeightPair)
    (hroot : rootPair ≤ L) (hne : L.map pairDiscriminant ≠ ⊥)
    (hint : ∀ x ∈ L, ∃ z : ℤ, pairForm x x = (z : ℚ)) :
    L = (slopeLine 2).comap pairDiscriminant ∨
      L = (slopeLine 3).comap pairDiscriminant := by
  apply original_lattice_preimage L hroot hne
  intro x hx
  exact original_integral_isotropy x (hint x hx)

set_option pp.maxSteps 20000 in
#check original_integral_isotropy
set_option pp.maxSteps 20000 in
#check original_integral_lattice_preimage
end Feit.E8A4OriginalIntegralGlueR50
