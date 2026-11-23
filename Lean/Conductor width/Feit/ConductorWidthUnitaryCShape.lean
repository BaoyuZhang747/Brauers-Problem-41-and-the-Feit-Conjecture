import Feit.ConductorWidthUnitaryCentralAny

/-! The smaller central label is even on negation, derived from the actual
trace -1 there and the coefficient pattern. This does not identify that
label with a quadratic character; the determinant calculation is separate. -/

noncomputable section
open scoped Classical BigOperators IsMulCommutative
namespace Feit.ConductorWidthUnitaryCentralAny
open OrdinaryAbelianCharacterLinesR12

variable {H V : Type} [Group H] [Finite H] [IsMulCommutative H]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
local instance centralShapeIrrFinite : Fintype (Irr H) := Fintype.ofFinite _
local instance centralShapeLinesFinite : Fintype (H →* ℂˣ) :=
  Fintype.ofEquiv (Irr H) (characterEquiv H)

theorem character_single_defect (R : Representation ℂ H V) (η : Irr H) (m : ℤ)
    (hm : coefficient R η = m) (ho : ∀ ξ, ξ ≠ η → coefficient R ξ = m + 1) (z : H) :
    R.character z = (m + 1 : ℂ) * (∑ ξ : Irr H, ξ z) - η z := by
  rw [coefficient_expansion]
  have hc (ξ : Irr H) : (coefficient R ξ : ℂ) = (m + 1 : ℂ) - if ξ = η then 1 else 0 := by
    by_cases he : ξ = η
    · subst ξ
      rw [hm, if_pos rfl]
      ring
    · rw [ho ξ he, if_neg he, Int.cast_add, Int.cast_one, sub_zero]
  simp_rw [hc, sub_mul]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

theorem small_label_value_one (R : Representation ℂ H V) (η : Irr H) (m : ℤ)
    (hm : coefficient R η = m) (ho : ∀ ξ, ξ ≠ η → coefficient R ξ = m + 1)
    (n : H) (hn : n ≠ 1) (ht : R.character n = -1) : η n = 1 := by
  have he := character_single_defect R η m hm ho n
  rw [sum_irreducible_characters H n, if_neg hn, mul_zero, zero_sub, ht] at he
  exact neg_injective he.symm

theorem small_label_value_one_of_parity (R : Representation ℂ H V) (η : Irr H) (m : ℤ)
    (hm : coefficient R η = m) (ho : ∀ ξ, ξ ≠ η → coefficient R ξ = m + 1)
    (n : H) (hn : n ≠ 1) (J : Module.End ℂ V)
    (hneg : R n = -J) (htr : LinearMap.trace ℂ V J = 1) : η n = 1 := by
  apply small_label_value_one R η m hm ho n hn
  change LinearMap.trace ℂ V (R n) = -1
  rw [hneg, map_neg, htr]

end Feit.ConductorWidthUnitaryCentralAny
