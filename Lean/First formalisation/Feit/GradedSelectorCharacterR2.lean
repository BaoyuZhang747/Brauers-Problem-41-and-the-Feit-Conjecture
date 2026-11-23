import Feit.GradedIsotypicTraceR2
import Feit.SourceSelectorSubspaceR2
import Feit.VirtualFiberProductTransport

/-! The graded isotypic character on the literal original subgroup
Stab_N(U,eta). Irreducibility is the source assumption on that actual action;
restriction, multiplicity, weighted trace and field bounds are conclusions. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.GradedSelectorCharacterR2
open SelectorStabilizerGeometryR2 SourceSelectorCoverR2

variable {N V : Type} [Group N] [Finite N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (R : Representation ℂ N V) (U : Subgroup N) (η : Irr U)

local instance : Fintype U := Fintype.ofFinite U

/-- The actual trace character of the full isotypic space under its original
stabilizer. The irreducibility premise is exactly the graded source premise. -/
def beta [Representation.IsIrreducible (betaRepresentation R U η)] :
    Irr (originalLower U η) :=
  Irr.ofOrdinary (ordinaryRealization (betaRepresentation R U η))

theorem beta_apply [Representation.IsIrreducible (betaRepresentation R U η)]
    (m : originalLower U η) : beta R U η m = (betaRepresentation R U η).character m :=
  congrFun (ordinaryRealization_character (betaRepresentation R U η)) m

omit [FiniteDimensional ℂ V] in
theorem stabilizer_irreducible [Representation.IsIrreducible (betaRepresentation R U η)] :
    Representation.IsIrreducible (IsotypicStabilizerTraceR2.representation R U η) := by
  apply (isIrreducible_comp_iff_of_surjective _ (stabilizerEquivOriginal U η).symm.toMonoidHom
    (stabilizerEquivOriginal U η).symm.surjective).mp
  change Representation.IsIrreducible (betaRepresentation R U η)
  infer_instance

theorem beta_field [Representation.IsIrreducible (betaRepresentation R U η)] :
    (beta R U η).field =
      characterField (IsotypicStabilizerTraceR2.representation R U η).character := by
  change characterField (beta R U η : originalLower U η → ℂ) = _
  rw [show (beta R U η : originalLower U η → ℂ) =
    (betaRepresentation R U η).character from funext (beta_apply R U η)]
  exact characterField_comp_eq_of_surjective
    (IsotypicStabilizerTraceR2.representation R U η).character
    (stabilizerEquivOriginal U η).symm (stabilizerEquivOriginal U η).symm.surjective

theorem beta_field_bounds [Representation.IsIrreducible (betaRepresentation R U η)]
    (hdegree : η.degree = 1) :
    η.field ≤ (beta R U η).field ∧
      (beta R U η).field ≤ characterField R.character ⊔ η.field := by
  let := stabilizer_irreducible R U η
  rw [beta_field]
  exact GradedIsotypicTraceR2.field_bounds R U η hdegree

omit [Finite N] [FiniteDimensional ℂ V] in
theorem original_val (m : originalLower U η) :
    IsotypicStabilizerTraceR2.inclusion U η ((stabilizerEquivOriginal U η).symm m) = m.val :=
  congrArg Subtype.val ((stabilizerEquivOriginal U η).apply_symm_apply m)

/-- Literal original-subgroup multiplicity one, with no multiplicity premise. -/
theorem multiplicity_one [Representation.IsIrreducible (betaRepresentation R U η)] :
    characterInnerProduct (beta R U η : originalLower U η → ℂ)
      (R.character ∘ (originalLower U η).subtype) = 1 := by
  let := stabilizer_irreducible R U η
  have he := VirtualFiberProduct.pairing_comp_equiv (stabilizerEquivOriginal U η).symm
    (IsotypicStabilizerTraceR2.representation R U η).character
    (R.character ∘ IsotypicStabilizerTraceR2.inclusion U η)
  rw [show (beta R U η : originalLower U η → ℂ) =
    (IsotypicStabilizerTraceR2.representation R U η).character ∘
      (stabilizerEquivOriginal U η).symm from funext (beta_apply R U η)]
  have hv : R.character ∘ (originalLower U η).subtype =
      (R.character ∘ IsotypicStabilizerTraceR2.inclusion U η) ∘
        (stabilizerEquivOriginal U η).symm := by
    funext m
    simp only [Function.comp_apply, Subgroup.subtype_apply, original_val]
  rw [hv]
  exact he.trans (GradedIsotypicTraceR2.multiplicity_one R U η)

/-- The full weighted trace formula in the source's original subgroup. -/
theorem character_formula [Representation.IsIrreducible (betaRepresentation R U η)]
    (hdegree : η.degree = 1) (m : originalLower U η) :
    beta R U η m = (Nat.card U : ℂ)⁻¹ *
      ∑ u : U, η u⁻¹ * R.character (m.val * u) := by
  rw [beta_apply]
  change (IsotypicStabilizerTraceR2.representation R U η).character
    ((stabilizerEquivOriginal U η).symm m) = _
  rw [GradedIsotypicTraceR2.character_formula R U η hdegree, original_val]

/-- The literal inclusion U into its original pair stabilizer. -/
def subgroupInclusion : U →* originalLower U η :=
  (stabilizerEquivOriginal U η).toMonoidHom.comp
    (IsotypicStabilizerTraceR2.subgroupInclusion U η)

/-- The actual original stabilizer character restricts to beta(1) eta. -/
theorem restriction_character [Representation.IsIrreducible (betaRepresentation R U η)]
    (hdegree : η.degree = 1) (u : U) :
    beta R U η (subgroupInclusion U η u) = beta R U η 1 * η u := by
  rw [beta_apply, beta_apply, Representation.char_one]
  change (IsotypicStabilizerTraceR2.representation R U η).character
    ((stabilizerEquivOriginal U η).symm ((stabilizerEquivOriginal U η)
      (IsotypicStabilizerTraceR2.subgroupInclusion U η u))) = _
  rw [(stabilizerEquivOriginal U η).symm_apply_apply]
  exact GradedIsotypicTraceR2.restriction_character R U η hdegree u

end Feit.GradedSelectorCharacterR2



