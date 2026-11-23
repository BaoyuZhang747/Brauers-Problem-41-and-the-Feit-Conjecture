import Feit.ConductorWidthSplitComplete
import Feit.ConductorWidthUnitarySmallCharacter

/-! The actual central components exhaust the GU3 Weil space and remain
irreducible on SU3. Consequently the actual SU3 small character occurs and
is the only occurring character of its degree. No distinctness of the
restricted component characters is assumed or required. -/

noncomputable section
open scoped Classical BigOperators
namespace Feit.ConductorWidthUnitary
open Representation ConductorWidthWeil IsotypicStabilizerTraceR2
open ConductorWidthCentralComponent ConductorWidthCentralHom

variable (q : ℕ) [Fact q.Prime] (hq : Admissible q)
local instance : Fintype (Irr (normOne q)) := Fintype.ofFinite _

abbrev centralSpace (η : Irr (normOne q)) :=
  space (unitaryLinearRepresentation q hq) (scalarHom q).range
    (imageIrr (scalarHom q) (scalarHom_injective q) η)

def centralSURepresentation (η : Irr (normOne q)) :
    Representation ℂ (SU3 q) (centralSpace q hq η) :=
  (component (unitaryLinearRepresentation q hq) (scalarHom q).range
    (scalarHom_range_central q) (imageIrr (scalarHom q) (scalarHom_injective q) η)).comp
      (specialInclusion q)

def centralSUInclusion (η : Irr (normOne q)) :
    IntertwiningMap (centralSURepresentation q hq η)
      ((unitaryLinearRepresentation q hq).comp (specialInclusion q)) where
  toLinearMap := (inclusion (unitaryLinearRepresentation q hq) (scalarHom q).range
    (scalarHom_range_central q) (imageIrr (scalarHom q) (scalarHom_injective q) η)).toLinearMap
  isIntertwining' g := rfl

def centralSUProjection (η : Irr (normOne q)) :
    IntertwiningMap ((unitaryLinearRepresentation q hq).comp (specialInclusion q))
      (centralSURepresentation q hq η) where
  toLinearMap := (projection (unitaryLinearRepresentation q hq) (scalarHom q).range
    (scalarHom_range_central q) (imageIrr (scalarHom q) (scalarHom_injective q) η)).toLinearMap
  isIntertwining' g := (projection (unitaryLinearRepresentation q hq) (scalarHom q).range
    (scalarHom_range_central q) (imageIrr (scalarHom q) (scalarHom_injective q) η)).isIntertwining'
      (specialInclusion q g)

theorem centralSU_projection_inclusion (η : Irr (normOne q)) (v : centralSpace q hq η) :
    centralSUProjection q hq η (centralSUInclusion q hq η v) = v :=
  projection_inclusion _ _ (scalarHom_range_central q) _ v

theorem centralSU_projection_other (η ξ : Irr (normOne q)) (hne : η ≠ ξ)
    (v : centralSpace q hq ξ) :
    centralSUProjection q hq η (centralSUInclusion q hq ξ v) = 0 :=
  projection_inclusion_other _ _ (scalarHom_range_central q) _ _
    (by rw [imageIrr_degree]; exact central_irr_degree q η)
    (by rw [imageIrr_degree]; exact central_irr_degree q ξ)
    (fun he => hne (imageIrr_injective _ _ he)) v

theorem centralSpace_rank (η : Irr (normOne q)) :
    (Module.finrank ℂ (centralSpace q hq η) : ℤ) = centralMultiplicity q hq η :=
  rank_eq_coefficient _ _ _ (scalarHom_range_central q) η (central_irr_degree q η)

theorem centralSpace_rank_sum :
    (∑ η : Irr (normOne q), Module.finrank ℂ (centralSpace q hq η)) =
      Module.finrank ℂ (RepresentationSpace q hq) := by
  rw [representation_space_dimension]
  have hs := centralMultiplicity_sum q hq
  have he : ((∑ η : Irr (normOne q), Module.finrank ℂ (centralSpace q hq η) : ℕ) : ℤ) =
      (q : ℤ)^3 := by
    push_cast
    simpa only [centralSpace_rank] using hs
  exact_mod_cast he

theorem centralSU_character (η : Irr (normOne q)) :
    (restrictCharacter q hq (centralCharacter q hq η)).character =
      (centralSURepresentation q hq η).character := by
  funext g
  rw [restrictCharacter_apply]
  exact congrFun (ConductorWidthCentralHom.ordinary_character
    (unitaryLinearRepresentation q hq) (scalarHom q) (scalarHom_injective q)
    (scalarHom_range_central q) (central_irr_degree q) (centralMultiplicity_positive q hq)
    (by rw [central_irr_card]; simpa only [Nat.cast_add, Nat.cast_one] using
      unitary_total_inner q hq) η) (specialInclusion q g)

theorem centralSU_occurs (η : Irr (normOne q)) :
    characterInnerProduct (restrictCharacter q hq (centralCharacter q hq η)).character
      (fun s => (unitaryLinearRepresentation q hq).character (specialInclusion q s)) ≠ 0 := by
  rw [centralSU_character]
  apply (characterInnerProduct_ne_zero_iff_nonzero_intertwiner
    (centralSURepresentation q hq η)
    ((unitaryLinearRepresentation q hq).comp (specialInclusion q))).mpr
  refine ⟨centralSUInclusion q hq η, ?_⟩
  have hr : 0 < Module.finrank ℂ (centralSpace q hq η) := by
    have hp := centralMultiplicity_positive q hq η
    rw [← centralSpace_rank q hq η] at hp
    exact_mod_cast hp
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hr
  intro he
  have hz := centralSU_projection_inclusion q hq η v
  rw [he] at hz
  change centralSUProjection q hq η 0 = v at hz
  rw [map_zero] at hz
  exact hv hz.symm

theorem smallSU_occurs :
    characterInnerProduct (smallSUCharacter q hq).character
      (fun s => (unitaryLinearRepresentation q hq).character (specialInclusion q s)) ≠ 0 :=
  centralSU_occurs q hq (smallCentralLabel q hq)

theorem smallSU_unique_degree (χ : OrdinaryIrreducibleCharacter (SU3 q))
    (hd : χ.degree = q * (q - 1))
    (hocc : characterInnerProduct χ.character
      (fun s => (unitaryLinearRepresentation q hq).character (specialInclusion q s)) ≠ 0) :
    χ.character = (smallSUCharacter q hq).character := by
  obtain ⟨η, he⟩ := ConductorWidthSplitComplete.character_eq_component
    ((unitaryLinearRepresentation q hq).comp (specialInclusion q))
    (centralSURepresentation q hq) (centralSUInclusion q hq) (centralSUProjection q hq)
    (centralSU_projection_inclusion q hq) (centralSU_projection_other q hq)
    (centralSpace_rank_sum q hq)
    (fun η => restrictCharacter q hq (centralCharacter q hq η))
    (centralSU_character q hq) χ hocc
  have hdeg := OrdinaryIrreducibleCharacter.degree_eq_of_character_eq he
  rw [restrictCharacter_degree, hd] at hdeg
  have hm := centralCharacter_degree q hq η
  rw [← hdeg] at hm
  have hq1 : 1 ≤ q := le_trans (by decide : 1 ≤ 3) (admissible_ge_three hq)
  have heη : η = smallCentralLabel q hq := (smallCentralLabel_unique q hq η).mp (by
    simpa only [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one] using hm.symm)
  subst η
  exact he

end Feit.ConductorWidthUnitary
