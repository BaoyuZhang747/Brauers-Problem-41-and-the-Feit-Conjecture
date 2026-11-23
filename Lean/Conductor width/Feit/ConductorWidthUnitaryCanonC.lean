import Feit.ConductorWidthUnitaryCentralAny
import Feit.ConductorWidthSympMagnitude
import Feit.ConductorWidthUnitaryWNorm

/-! Central moments and the selected smaller label for the canonical
symplectic Weil representation restricted to the literal original GU3.
It is kept distinct from the earlier arbitrary linearization. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitaryCanonical
open ConductorWidthUnitary ConductorWidthWeil ConductorWidthUnitaryCentralAny

variable (q : ℕ) [Fact q.Prime]
local instance canonicalCentralIrrFinite : Fintype (Irr (normOne q)) := Fintype.ofFinite _
local instance canonicalCentralGUFinite : Fintype (GU3 q) := Fintype.ofFinite _

def centralRepresentation (hq : Admissible q) :
    Representation ℂ (normOne q) (RepresentationSpace q hq) :=
  (sympWeilRestriction q hq).comp (scalarHom q)

def multiplicity (hq : Admissible q) (η : Irr (normOne q)) : ℤ :=
  coefficient (centralRepresentation q hq) η

theorem central_product (hq : Admissible q) (z : normOne q) :
    (centralRepresentation q hq).character z * (centralRepresentation q hq).character z⁻¹ =
      if z = 1 then (q : ℂ)^6 else 1 := by
  by_cases hz : z = 1
  · subst z
    simp only [ite_true, inv_one, Representation.char_one, representation_space_dimension q hq,
      Nat.cast_pow]
    ring
  · rw [if_neg hz]
    change (sympWeilRestriction q hq).character (scalarHom q z) *
      (sympWeilRestriction q hq).character (scalarHom q z⁻¹) = 1
    rw [map_inv, mul_comm, sympWeilRestriction_character_product]
    change ((q : ℂ)^2)^eigenDimension q (scalar q z) 1 = 1
    rw [eigenDimension_scalar_one q z hz, pow_zero]

theorem multiplicity_pattern (hq : Admissible q) :
    ∃ η : Irr (normOne q), multiplicity q hq η = (q : ℤ) * (q - 1) ∧
      ∀ ξ : Irr (normOne q), ξ ≠ η → multiplicity q hq ξ = (q : ℤ) * (q - 1) + 1 :=
  normOne_pattern q (centralRepresentation q hq) (representation_space_dimension q hq)
    (central_product q hq)

def smallLabel (hq : Admissible q) : Irr (normOne q) := (multiplicity_pattern q hq).choose

theorem small_multiplicity (hq : Admissible q) :
    multiplicity q hq (smallLabel q hq) = (q : ℤ) * (q - 1) :=
  (multiplicity_pattern q hq).choose_spec.1

theorem other_multiplicity (hq : Admissible q) (ξ : Irr (normOne q)) (hξ : ξ ≠ smallLabel q hq) :
    multiplicity q hq ξ = (q : ℤ) * (q - 1) + 1 :=
  (multiplicity_pattern q hq).choose_spec.2 ξ hξ

theorem multiplicity_positive (hq : Admissible q) (ξ : Irr (normOne q)) :
    0 < multiplicity q hq ξ := by
  have hq3 : (3 : ℤ) ≤ q := by exact_mod_cast admissible_ge_three hq
  by_cases hξ : ξ = smallLabel q hq
  · rw [hξ, small_multiplicity]
    nlinarith
  · rw [other_multiplicity q hq ξ hξ]
    nlinarith

theorem total_inner (hq : Admissible q) :
    characterInnerProduct (sympWeilRestriction q hq).character
      (sympWeilRestriction q hq).character = (q + 1 : ℂ) := by
  have hp (g : GU3 q) :
      (sympWeilRestriction q hq).character g * (sympWeilRestriction q hq).character g⁻¹ =
        (Nat.card {v : NaturalSpace q // operator q g v = v} : ℂ) := by
    rw [mul_comm, sympWeilRestriction_character_product, operator_fixed_card]
    simp only [Nat.cast_pow]
  unfold characterInnerProduct
  rw [Subsingleton.elim (Fintype.ofFinite (GU3 q)) (inferInstance : Fintype (GU3 q))]
  simp_rw [hp]
  rw [← Nat.cast_sum, sum_fixed_vectors q hq, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (Nat.card (GU3 q) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  field_simp

end Feit.ConductorWidthUnitaryCanonical
