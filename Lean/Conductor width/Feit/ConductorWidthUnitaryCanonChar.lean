import Feit.ConductorWidthUnitaryCanonC
import Feit.ConductorWidthCentralHom

/-! Every actual central component of the canonical GU3 representation is
irreducible, as is its literal SU3 restriction. The exact original projector
image is retained; occurrence does not presume a chosen small label. -/

noncomputable section
namespace Feit.ConductorWidthUnitaryCanonical
open ConductorWidthUnitary ConductorWidthWeil ConductorWidthCentralHom
open ConductorWidthCentralComponent IsotypicStabilizerTraceR2 Representation

variable (q : ℕ) [Fact q.Prime] (hq : Admissible q)

def ordinary (η : Irr (normOne q)) : OrdinaryIrreducibleCharacter (GU3 q) :=
  ConductorWidthCentralHom.ordinary (sympWeilRestriction q hq)
    (scalarHom q) (scalarHom_injective q) (scalarHom_range_central q)
    (central_irr_degree q) (multiplicity_positive q hq)
    (by rw [central_irr_card]; simpa only [Nat.cast_add, Nat.cast_one] using total_inner q hq) η

abbrev componentSpace (η : Irr (normOne q)) :=
  space (sympWeilRestriction q hq) (scalarHom q).range
    (imageIrr (scalarHom q) (scalarHom_injective q) η)

def componentRepresentation (η : Irr (normOne q)) :
    Representation ℂ (GU3 q) (componentSpace q hq η) :=
  component (sympWeilRestriction q hq) (scalarHom q).range
    (scalarHom_range_central q) (imageIrr (scalarHom q) (scalarHom_injective q) η)

theorem ordinary_character (η : Irr (normOne q)) :
    (ordinary q hq η).character = (componentRepresentation q hq η).character :=
  ConductorWidthCentralHom.ordinary_character _ _ _ _ _ _ _ _

theorem ordinary_degree (η : Irr (normOne q)) :
    ((ordinary q hq η).degree : ℤ) = multiplicity q hq η :=
  ConductorWidthCentralHom.ordinary_degree _ _ _ _ _ _ _ _

theorem component_irreducible (η : Irr (normOne q)) :
    IsIrreducible (componentRepresentation q hq η) := by
  letI := (ordinary q hq η).irreducible
  exact MatchedTensorNormal.isIrreducible_of_character_eq
    (ordinary q hq η).representation (componentRepresentation q hq η) (ordinary_character q hq η)

def specialComponent (η : Irr (normOne q)) :
    Representation ℂ (SU3 q) (componentSpace q hq η) :=
  (componentRepresentation q hq η).comp (specialInclusion q)

theorem special_character (η : Irr (normOne q)) :
    (restrictCharacter q hq (ordinary q hq η)).character = (specialComponent q hq η).character := by
  funext g
  rw [restrictCharacter_apply]
  exact congrFun (ordinary_character q hq η) (specialInclusion q g)

theorem special_irreducible (η : Irr (normOne q)) :
    IsIrreducible (specialComponent q hq η) := by
  letI := (restrictCharacter q hq (ordinary q hq η)).irreducible
  exact MatchedTensorNormal.isIrreducible_of_character_eq
    (restrictCharacter q hq (ordinary q hq η)).representation
    (specialComponent q hq η) (special_character q hq η)

def specialInclusionMap (η : Irr (normOne q)) :
    IntertwiningMap (specialComponent q hq η)
      ((sympWeilRestriction q hq).comp (specialInclusion q)) where
  toLinearMap := (componentSpace q hq η).subtype
  isIntertwining' _ := rfl

theorem special_occurs (η : Irr (normOne q)) :
    characterInnerProduct (specialComponent q hq η).character
      (fun s => (sympWeilRepresentation q hq).character
        (unitarySymp q (specialInclusion q s))) ≠ 0 := by
  apply (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
    (specialComponent q hq η) ((sympWeilRestriction q hq).comp (specialInclusion q))).mpr
  refine ⟨specialInclusionMap q hq η, ?_⟩
  have hr : 0 < Module.finrank ℂ (componentSpace q hq η) :=
    image_rank_positive (sympWeilRestriction q hq) (scalarHom q) (scalarHom_injective q)
      (scalarHom_range_central q) (central_irr_degree q) (multiplicity_positive q hq) η
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hr
  intro he
  apply hv
  apply Subtype.ext
  exact congrArg (fun f : IntertwiningMap (specialComponent q hq η)
    ((sympWeilRestriction q hq).comp (specialInclusion q)) => f v) he

end Feit.ConductorWidthUnitaryCanonical
