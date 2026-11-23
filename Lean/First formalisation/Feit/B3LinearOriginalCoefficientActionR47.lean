import Feit.B3LinearOriginalCharacterActionsR47
import Feit.CommutantPrimitiveSemilinearReturnR24
import Feit.SemilinearCharacterTransportR22
import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! Coefficient conjugation of the SAME B3 sign ranges. The original
rational matrix unit and unnormalized corrected operator are fixed by
the actual coefficient response. Sending the normalization root to its
negative then exchanges the literal projectors and their trace characters.
Together with the independently proved sign distinctness this excludes
rational values; an at-most-quadratic coefficient bound is therefore exact.
The coefficient model/response and its same-original-block identification
remain explicit source obligations, not a character-swap premise. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalCoefficientActionR47
open Representation B3LinearSignProjectorsR46

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] (rho : Representation ℂ G V)
  (e C : IntertwiningMap rho rho) (t : ℂ)

def signProjector : IntertwiningMap rho rho :=
  (2 : ℂ)⁻¹ • (e + e * (t⁻¹ • C))

variable (sigma : ℂ ≃ₐ[ℚ] ℂ)
local instance : RingHomInvPair sigma.toRingEquiv.toRingHom sigma.symm.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv sigma.toRingEquiv
local instance : RingHomInvPair sigma.symm.toRingEquiv.toRingHom sigma.toRingEquiv.toRingHom :=
  RingHomInvPair.of_ringEquiv_symm sigma.toRingEquiv

variable (S : V ≃ₛₗ[sigma.toRingEquiv.toRingHom] V)
  (he : ∀ x, S (e x)=e (S x)) (hC : ∀ x, S (C x)=C (S x))
  (ht : sigma t = -t)
  (hR : ∀ g x, S (rho g x)=rho g (S x))

include he hC ht in
theorem original_projector_coefficient_exchange (x : V) :
    S (signProjector rho e C t x)=signProjector rho e C (-t) (S x) := by
  change S ((2 : ℂ)⁻¹ • (e x + e (t⁻¹ • C x))) =
    (2 : ℂ)⁻¹ • (e (S x) + e ((-t)⁻¹ • C (S x)))
  simp only [map_smulₛₗ,map_add,he,map_smul,hC,map_inv₀,map_ofNat]
  change (2 : ℂ)⁻¹ • (e (S x) + (sigma t)⁻¹ • e (C (S x))) =
    (2 : ℂ)⁻¹ • (e (S x) + (-t)⁻¹ • e (C (S x)))
  rw [ht]

include he hC ht hR in
theorem original_character_coefficient_exchange (g : G) :
    (signProjector rho e C (-t)).range.toRepresentation.character g =
      sigma ((signProjector rho e C t).range.toRepresentation.character g) := by
  let E := CommutantPrimitiveSemilinearReturnR24.rangeTransport sigma.toRingEquiv S
    (signProjector rho e C t).toLinearMap (signProjector rho e C (-t)).toLinearMap
    (original_projector_coefficient_exchange rho e C t sigma S he hC ht)
  apply SemilinearCharacterTransportR22.character_transport
    (signProjector rho e C t).range.toRepresentation
    (signProjector rho e C (-t)).range.toRepresentation sigma.toRingEquiv E
  intro a x
  apply Subtype.ext
  exact hR a (x : V)

include he hC ht hR in
theorem original_sign_field_not_rational
    (hne : (signProjector rho e C (-t)).range.toRepresentation.character ≠
      (signProjector rho e C t).range.toRepresentation.character) :
    characterField (signProjector rho e C t).range.toRepresentation.character ≠ ⊥ := by
  intro hb
  apply hne
  funext g
  rw [original_character_coefficient_exchange rho e C t sigma S he hC ht hR g]
  have hmem := mem_characterField (signProjector rho e C t).range.toRepresentation.character g
  rw [hb] at hmem
  obtain ⟨r,hr⟩ := (IntermediateField.mem_bot).mp hmem
  rw [←hr]
  exact sigma.commutes r

include he hC ht hR in
theorem original_sign_field_exact
    (hne : (signProjector rho e C (-t)).range.toRepresentation.character ≠
      (signProjector rho e C t).range.toRepresentation.character)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    (hupper : characterField (signProjector rho e C t).range.toRepresentation.character ≤ K)
    (hdegree : Module.finrank ℚ K ≤ 2) :
    characterField (signProjector rho e C t).range.toRepresentation.character = K := by
  let F := characterField (signProjector rho e C t).range.toRepresentation.character
  letI : FiniteDimensional ℚ F := FiniteDimensional.of_injective
    (IntermediateField.inclusion hupper).toLinearMap (IntermediateField.inclusion hupper).injective
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hneOne : Module.finrank ℚ F ≠ 1 := by
    intro h
    exact original_sign_field_not_rational rho e C t sigma S he hC ht hR hne
      (IntermediateField.finrank_eq_one_iff.mp h)
  apply IntermediateField.eq_of_le_of_finrank_le hupper
  change Module.finrank ℚ K ≤ Module.finrank ℚ F
  omega

end Feit.B3LinearOriginalCoefficientActionR47
