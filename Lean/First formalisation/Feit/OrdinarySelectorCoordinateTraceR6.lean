import Feit.OrdinarySelectorCoordinateTransportR6

/-! Exact coordinate transport of the selected irreducible beta. Its values
are proved equal by the literal projector formula and finite-sum reindexing,
even though the two chosen realizations have different underlying spaces.
No beta-comparison or field-comparison premise is introduced. The direct
consumer identifies the canonical uniform beta with the original centered
beta used in the source scalar-value calculation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical BigOperators
namespace Feit.OrdinarySelectorCoordinateTraceR6
open SelectorStabilizerGeometryR2 SourceSelectorCoverR2
open OrdinarySelectorCoordinateTransportR6

local instance {G : Type} [Group G] [Finite G] (U : Subgroup G) : Fintype U :=
  Fintype.ofFinite U

section Formula
variable {G : Type} [Group G] [Finite G]
  (U : Subgroup G) (η : Irr U) (χ : Irr G)
  (hmult : characterInnerProduct (η : U → ℂ)
    (χ.realization.representation.character ∘ U.subtype) = 1)

theorem beta_projector (m : originalLower U η) :
    beta χ.realization.representation U η hmult m = η 1 / (Nat.card U : ℂ) *
      ∑ u : U, η u⁻¹ * χ (m.val * u.val) := by
  have hy := congrArg Subtype.val ((stabilizerEquivOriginal U η).apply_symm_apply m)
  change IsotypicStabilizerTraceR2.inclusion U η
    ((stabilizerEquivOriginal U η).symm m) = m.val at hy
  rw [beta_apply]
  change (IsotypicStabilizerTraceR2.representation χ.realization.representation U η).character
    ((stabilizerEquivOriginal U η).symm m) = _
  rw [IsotypicStabilizerTraceR2.character_formula, hy]
  have hχ : χ.realization.representation.character = (χ : G → ℂ) := χ.realization_character
  rw [hχ]
end Formula

variable {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
  (e : A ≃* B) (U : Subgroup A) (η : Irr U) (χ : Irr B)
  (hmult : characterInnerProduct (eta e U η : upper e U → ℂ)
    (χ.realization.representation.character ∘ (upper e U).subtype) = 1)

include hmult in
theorem pullback_multiplicity :
    characterInnerProduct (η : U → ℂ)
      ((VirtualFiberProduct.pullbackIrr e χ).realization.representation.character ∘ U.subtype) = 1 := by
  have ho : (VirtualFiberProduct.pullbackIrr e χ).realization.representation.character =
      (VirtualFiberProduct.pullbackIrr e χ : A → ℂ) :=
    (VirtualFiberProduct.pullbackIrr e χ).realization_character
  have hn : χ.realization.representation.character = (χ : B → ℂ) := χ.realization_character
  rw [ho]
  rw [hn] at hmult
  exact (restriction_pairing e U η χ).trans hmult

omit [Finite A] [Finite B] in
@[simp] theorem lowerEquiv_val (m : originalLower U η) :
    (lowerEquiv e U η m).val = e m.val := rfl

theorem beta_apply_transport (m : originalLower U η) :
    beta (VirtualFiberProduct.pullbackIrr e χ).realization.representation U η
        (pullback_multiplicity e U η χ hmult) m =
      beta χ.realization.representation (upper e U) (eta e U η) hmult
        (lowerEquiv e U η m) := by
  rw [beta_projector, beta_projector]
  have hcard : Nat.card U = Nat.card (upper e U) := Nat.card_congr (upperEquiv e U).toEquiv
  have hη : eta e U η 1 = η 1 := by
    simpa only [map_one] using eta_original e U η (1 : U)
  rw [hcard, hη]
  congr 1
  apply Fintype.sum_equiv (upperEquiv e U).toEquiv
  intro u
  change η u⁻¹ * VirtualFiberProduct.pullbackIrr e χ (m.val * u.val) =
    eta e U η ((upperEquiv e U u)⁻¹) *
      χ ((lowerEquiv e U η m).val * (upperEquiv e U u).val)
  rw [← (upperEquiv e U).map_inv, eta_original, VirtualFiberProduct.pullbackIrr_apply]
  simp only [map_mul, lowerEquiv_val, upperEquiv_val]

theorem beta_character_transport :
    beta (VirtualFiberProduct.pullbackIrr e χ).realization.representation U η
        (pullback_multiplicity e U η χ hmult) =
      VirtualFiberProduct.pullbackIrr (lowerEquiv e U η)
        (beta χ.realization.representation (upper e U) (eta e U η) hmult) := by
  apply Irr.ext
  intro m
  rw [VirtualFiberProduct.pullbackIrr_apply]
  exact beta_apply_transport e U η χ hmult m

theorem beta_field_transport :
    (beta (VirtualFiberProduct.pullbackIrr e χ).realization.representation U η
      (pullback_multiplicity e U η χ hmult)).field =
        (beta χ.realization.representation (upper e U) (eta e U η) hmult).field := by
  rw [beta_character_transport]
  exact VirtualCentralizer.pullbackIrr_field _ _

end Feit.OrdinarySelectorCoordinateTraceR6
