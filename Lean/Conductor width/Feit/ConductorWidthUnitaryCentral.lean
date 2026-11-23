import Feit.ConductorWidthWeilMagnitude
import Feit.ConductorWidthUnitaryScalar
import Feit.ConductorWidthUnitaryExtraction
import Feit.OrdinaryAbelianCharacterLinesR12
import Feit.OrdinaryCharacterAction
import Feit.OrdinaryVirtualExpansionR2

/-! Actual central multiplicities of the constructed GU3 representation.
The scalar restriction, its integral coefficients, their degree sum and
their square sum are calculated from the proved absolute-square formula.
No choice of normalized Weil signs is used. -/

noncomputable section
open scoped Classical BigOperators IsMulCommutative
namespace Feit.ConductorWidthUnitary
open ConductorWidthWeil OrdinaryAbelianCharacterLinesR12

variable (q : ℕ) [Fact q.Prime]
local instance centralNormOneFinite : Fintype (normOne q) := Fintype.ofFinite _
local instance centralIrrFinite : Fintype (Irr (normOne q)) := Fintype.ofFinite _

def scalarRestriction (hq : Admissible q) :
    Representation ℂ (normOne q) (RepresentationSpace q hq) :=
  (unitaryLinearRepresentation q hq).comp (scalarHom q)

def centralMultiplicity (hq : Admissible q) (η : Irr (normOne q)) : ℤ :=
  OrdinaryVirtualExpansionR2.character (scalarRestriction q hq) η

theorem centralMultiplicity_nonnegative (hq : Admissible q) (η : Irr (normOne q)) :
    0 ≤ centralMultiplicity q hq η :=
  OrdinaryVirtualExpansionR2.coefficient_nonnegative _ _

theorem central_irr_degree (η : Irr (normOne q)) : η.degree = 1 :=
  η.realization.degree_eq_one_of_isMulCommutative

theorem central_irr_card : Nat.card (Irr (normOne q)) = q + 1 := by
  letI : HasEnoughRootsOfUnity ℂ (Monoid.exponent (normOne q)) :=
    HasEnoughRootsOfUnity.of_card_le (by rw [Complex.card_rootsOfUnity])
  rw [Nat.card_congr (characterEquiv (normOne q)),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (normOne q) ℂ, normOne_card]

theorem centralMultiplicity_sum (hq : Admissible q) :
    (∑ η : Irr (normOne q), centralMultiplicity q hq η) = (q : ℤ)^3 := by
  have he := congrFun (OrdinaryVirtualExpansionR2.character_values (scalarRestriction q hq)) 1
  rw [VirtualCharacter.character_one, Representation.char_one] at he
  have hd : VirtualCharacter.degree (OrdinaryVirtualExpansionR2.character (scalarRestriction q hq)) =
      ∑ η : Irr (normOne q), centralMultiplicity q hq η := by
    unfold VirtualCharacter.degree
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [central_irr_degree, Nat.cast_one, mul_one]
    rfl
  rw [hd, representation_space_dimension q hq] at he
  exact_mod_cast he

theorem eigenDimension_scalar_one (z : normOne q) (hz : z ≠ 1) :
    eigenDimension q (scalar q z) 1 = 0 := by
  have he := eigenDimension_scalar_mul q z z⁻¹ 1
  simpa only [mul_inv_cancel, mul_one, eigenDimension_one, inv_eq_one, if_neg hz] using he

theorem scalar_trace_product (hq : Admissible q) (z : normOne q) :
    (scalarRestriction q hq).character z * (scalarRestriction q hq).character z⁻¹ =
      if z = 1 then (q : ℂ)^6 else 1 := by
  by_cases hz : z = 1
  · subst z
    simp only [ite_true, inv_one, Representation.char_one, representation_space_dimension q hq,
      Nat.cast_pow]
    ring
  · rw [if_neg hz]
    change (unitaryLinearRepresentation q hq).character (scalarHom q z) *
      (unitaryLinearRepresentation q hq).character (scalarHom q z⁻¹) = 1
    rw [map_inv, mul_comm, unitary_linear_character_product]
    change ((q : ℂ)^2)^eigenDimension q (scalar q z) 1 = 1
    rw [eigenDimension_scalar_one q z hz, pow_zero]

theorem scalar_pairing (hq : Admissible q) :
    (q + 1 : ℂ) * characterInnerProduct (scalarRestriction q hq).character
      (scalarRestriction q hq).character = (q : ℂ)^6 + q := by
  have hc : Fintype.card (normOne q) = q + 1 := by
    simpa only [Nat.card_eq_fintype_card] using normOne_card q
  have hs : (∑ z : normOne q, if z = 1 then (q : ℂ)^6 else 1) = (q : ℂ)^6 + q := by
    calc
      _ = ∑ z : normOne q, (1 + if z = 1 then (q : ℂ)^6 - 1 else 0) := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : z = 1 <;> simp [hz]
      _ = _ := by simp [Finset.sum_add_distrib, hc]; ring
  unfold characterInnerProduct
  rw [Subsingleton.elim (Fintype.ofFinite (normOne q)) (inferInstance : Fintype (normOne q))]
  simp_rw [scalar_trace_product]
  rw [hs, normOne_card, Nat.cast_add, Nat.cast_one]
  have hn : (q + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero q)
  field_simp

theorem centralMultiplicity_square_sum (hq : Admissible q) :
    (q + 1 : ℤ) * (∑ η : Irr (normOne q), (centralMultiplicity q hq η)^2) = (q : ℤ)^6 + q := by
  have hv := virtual_pairing (OrdinaryVirtualExpansionR2.character (scalarRestriction q hq))
    (OrdinaryVirtualExpansionR2.character (scalarRestriction q hq))
  rw [OrdinaryVirtualExpansionR2.character_values,
    Finsupp.sum_fintype _ _ (fun _ => by simp)] at hv
  have hs : characterInnerProduct (scalarRestriction q hq).character
      (scalarRestriction q hq).character =
        ((∑ η : Irr (normOne q), (centralMultiplicity q hq η)^2 : ℤ) : ℂ) := by
    simpa only [centralMultiplicity, pow_two] using hv
  have hp := scalar_pairing q hq
  rw [hs] at hp
  exact_mod_cast hp

end Feit.ConductorWidthUnitary
