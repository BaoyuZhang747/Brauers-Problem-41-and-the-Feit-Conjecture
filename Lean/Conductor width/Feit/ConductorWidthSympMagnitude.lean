import Feit.ConductorWidthSympNorm
import Feit.ConductorWidthWeilMagnitude

/-! Magnitude for the canonical symplectic Weil representation and its
literal GU3 restriction. This reuses the proved Weyl basis calculation. -/

noncomputable section
open scoped Classical
namespace Feit.ConductorWidthWeil
open ConductorWidthUnitary FiniteAdditiveCharacterFieldR2
variable (q : ℕ) [Fact q.Prime]

theorem sympWeil_character_product (hq : Admissible q) (g : Symp q) :
    (sympWeilRepresentation q hq).character g⁻¹ *
      (sympWeilRepresentation q hq).character g =
      (Nat.card {v : Space q // sympVector q g v = v} : ℂ) := by
  letI : Fintype (Space q) := Fintype.ofFinite _
  have h := weyl_character_product (symplectic q) (symplectic_alternating q)
    (primeCharacter q) (fun v => heisenbergRepresentation q hq (lift q v))
    (heisenbergRepresentation_lift_mul q hq) (q ^ 3)
    (pow_pos (Fact.out : q.Prime).pos 3)
    (fun v => by simpa only [Nat.cast_pow] using heisenbergRepresentation_lift_trace q hq v)
    (symp_space_card q) (representation_space_dimension q hq)
    (sympWeilRepresentation q hq) g (sympVector q g) (fun v => by
      simpa only [sympAction_lift] using sympWeilRepresentation_covariance q hq g (lift q v))
  rw [Fintype.card_eq_nat_card] at h
  exact h

def sympWeilRestriction (hq : Admissible q) :
    Representation ℂ (GU3 q) (RepresentationSpace q hq) :=
  (sympWeilRepresentation q hq).comp (unitarySymp q)

theorem sympWeilRestriction_covariance (hq : Admissible q) (g : GU3 q) (h : Heisenberg q) :
    sympWeilRestriction q hq g * heisenbergRepresentation q hq h =
      heisenbergRepresentation q hq (unitaryAction q g h) * sympWeilRestriction q hq g := by
  simpa only [sympWeilRestriction, MonoidHom.comp_apply, sympAction_unitary] using
    sympWeilRepresentation_covariance q hq (unitarySymp q g) h

theorem sympWeilRestriction_character_product (hq : Admissible q) (g : GU3 q) :
    (sympWeilRestriction q hq).character g⁻¹ * (sympWeilRestriction q hq).character g =
      ((q ^ 2) ^ eigenDimension q g 1 : ℂ) := by
  have h := sympWeil_character_product q hq (unitarySymp q g)
  simp only [unitarySymp_vector, unitary_fixed_card, Nat.cast_pow] at h
  simpa only [sympWeilRestriction, Representation.character, MonoidHom.comp_apply, map_inv] using h

theorem sympWeilRestriction_character_normSq (hq : Admissible q) (g : GU3 q) :
    (Complex.normSq ((sympWeilRestriction q hq).character g) : ℂ) =
      ((q ^ 2) ^ eigenDimension q g 1 : ℂ) := by
  have h := sympWeilRestriction_character_product q hq g
  rw [ComplexCharacterConjugation.character_inv] at h
  simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def] using h

end Feit.ConductorWidthWeil
