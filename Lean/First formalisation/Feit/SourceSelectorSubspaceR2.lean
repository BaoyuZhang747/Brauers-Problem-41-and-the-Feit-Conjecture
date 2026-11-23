import Feit.SourceSelectorCoverR2
import Feit.IsotypicSubspaceTransportR2

/-! The actual selector representation on the original isotypic subspace.
Its stability is derived from the constructed cover action. Multiplicity one
proves irreducibility, the original normalizer representation is recovered
exactly, and restriction gives the same scalar on the entire centralizer.
The common coefficient-return existence is a separate final bridge. -/

noncomputable section
namespace Feit.SourceSelectorCoverR2

open SelectorStabilizerGeometryR2

set_option maxHeartbeats 800000

variable {N V : Type} [Group N] [Finite N] [Group.IsPerfect N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr N) (R : Representation ℂ N V) [Representation.IsIrreducible R]
  (hχ : ∀ n, R.character n = χ n) (U : Subgroup N) (η : Irr U)

abbrev selectorSpace := IsotypicStabilizerTraceR2.space R U η

def lowerRepresentation : Representation ℂ (lower χ R hχ U η) (selectorSpace R U η) :=
  IsotypicSubspaceTransportR2.actionRepresentation R U η
    ((representation χ R hχ).comp (lower χ R hχ U η).subtype)
    (lowerSubgroupAction χ R hχ U η) (lowerSubgroupAction_eta χ R hχ U η)
    (fun g u => representation_intertwines χ R hχ g.val u)

@[simp] theorem lowerRepresentation_apply_val (g : lower χ R hχ U η)
    (v : selectorSpace R U η) :
    (lowerRepresentation χ R hχ U η g v : V) = representation χ R hχ g.val v := rfl

def stabilizerEmbedding : IsotypicStabilizerTraceR2.stabilizer U η →* lower χ R hχ U η :=
  ((embedding χ R hχ).comp (IsotypicStabilizerTraceR2.inclusion U η)).codRestrict
    (lower χ R hχ U η) (fun y =>
      (embedding_mem_lower χ R hχ U η _).mpr ⟨y, rfl⟩)

@[simp] theorem stabilizerEmbedding_val (y : IsotypicStabilizerTraceR2.stabilizer U η) :
    (stabilizerEmbedding χ R hχ U η y : Cover χ R hχ) =
      embedding χ R hχ (IsotypicStabilizerTraceR2.inclusion U η y) := rfl

theorem lowerRepresentation_comp_stabilizer :
    (lowerRepresentation χ R hχ U η).comp (stabilizerEmbedding χ R hχ U η) =
      IsotypicStabilizerTraceR2.representation R U η := by
  apply MonoidHom.ext
  intro y
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change representation χ R hχ (embedding χ R hχ _) v = R _ v
  rw [representation_embedding]

omit [Group.IsPerfect N] [Nontrivial V] [Representation.IsIrreducible R] in
theorem stabilizerRepresentation_irreducible
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    Representation.IsIrreducible (IsotypicStabilizerTraceR2.representation R U η) := by
  let : Representation.IsIrreducible η.realization.representation := η.realization.irreducible
  obtain ⟨e⟩ := IsotypicStabilizerTraceR2.nonempty_restriction_equiv R U η hmult
  let : Representation.IsIrreducible ((IsotypicStabilizerTraceR2.representation R U η).comp
      (IsotypicStabilizerTraceR2.subgroupInclusion U η)) :=
    isIrreducible_of_representationEquiv e.symm
  exact WreathTensor.irreducible_of_comp _ (IsotypicStabilizerTraceR2.subgroupInclusion U η)

theorem lowerRepresentation_irreducible
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    Representation.IsIrreducible (lowerRepresentation χ R hχ U η) := by
  let : Representation.IsIrreducible (IsotypicStabilizerTraceR2.representation R U η) :=
    stabilizerRepresentation_irreducible R U η hmult
  let : Representation.IsIrreducible
      ((lowerRepresentation χ R hχ U η).comp (stabilizerEmbedding χ R hχ U η)) := by
    rw [lowerRepresentation_comp_stabilizer]
    infer_instance
  exact WreathTensor.irreducible_of_comp _ (stabilizerEmbedding χ R hχ U η)

def stabilizerEquivOriginal : IsotypicStabilizerTraceR2.stabilizer U η ≃* originalLower U η :=
  MonoidHom.ofInjective (f := IsotypicStabilizerTraceR2.inclusion U η)
    (Subtype.coe_injective.comp Subtype.coe_injective)

def betaRepresentation : Representation ℂ (originalLower U η) (selectorSpace R U η) :=
  (IsotypicStabilizerTraceR2.representation R U η).comp
    (stabilizerEquivOriginal U η).symm.toMonoidHom

omit [Group.IsPerfect N] [FiniteDimensional ℂ V] [Nontrivial V]
  [Representation.IsIrreducible R] in
theorem betaRepresentation_apply_val (m : originalLower U η) (v : selectorSpace R U η) :
    (betaRepresentation R U η m v : V) = R m.val v := by
  have he := congrArg Subtype.val ((stabilizerEquivOriginal U η).apply_symm_apply m)
  change IsotypicStabilizerTraceR2.inclusion U η ((stabilizerEquivOriginal U η).symm m) = m.val at he
  change R (IsotypicStabilizerTraceR2.inclusion U η ((stabilizerEquivOriginal U η).symm m)) v = _
  rw [he]

omit [Group.IsPerfect N] [Nontrivial V] [Representation.IsIrreducible R] in
theorem betaRepresentation_irreducible
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    Representation.IsIrreducible (betaRepresentation R U η) :=
  (isIrreducible_comp_iff_of_surjective _ (stabilizerEquivOriginal U η).symm.toMonoidHom
    (stabilizerEquivOriginal U η).symm.surjective).mpr
    (stabilizerRepresentation_irreducible R U η hmult)

def originalLowerEmbedding : originalLower U η →* lower χ R hχ U η :=
  ((embedding χ R hχ).comp (originalLower U η).subtype).codRestrict
    (lower χ R hχ U η) (fun m => (embedding_mem_lower χ R hχ U η m).mpr m.property)

theorem lowerRepresentation_comp_original :
    (lowerRepresentation χ R hχ U η).comp (originalLowerEmbedding χ R hχ U η) =
      betaRepresentation R U η := by
  apply MonoidHom.ext
  intro m
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  rw [betaRepresentation_apply_val]
  change representation χ R hχ (embedding χ R hχ m.val) v = _
  rw [representation_embedding]

theorem lowerRepresentation_centralizer
    (c : Subgroup.centralizer (normal χ R hχ : Set (Cover χ R hχ))) :
    lowerRepresentation χ R hχ U η ⟨c.val, centralizer_le_lower χ R hχ U η c.property⟩ =
      (centralizerCharacter χ R hχ c : ℂ) • (1 : Module.End ℂ (selectorSpace R U η)) := by
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change representation χ R hχ c.val v = (centralizerCharacter χ R hχ c : ℂ) • (v : V)
  rw [representation_centralizer]
  rfl

def beta (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    Irr (originalLower U η) := by
  let : Representation.IsIrreducible (betaRepresentation R U η) :=
    betaRepresentation_irreducible R U η hmult
  exact Irr.ofOrdinary (ordinaryRealization (betaRepresentation R U η))

omit [Group.IsPerfect N] [Nontrivial V] [Representation.IsIrreducible R] in
theorem beta_apply (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (m : originalLower U η) :
    beta R U η hmult m = (betaRepresentation R U η).character m := by
  let : Representation.IsIrreducible (betaRepresentation R U η) :=
    betaRepresentation_irreducible R U η hmult
  exact congrFun (ordinaryRealization_character (betaRepresentation R U η)) m

omit [Group.IsPerfect N] [Nontrivial V] [Representation.IsIrreducible R] in
theorem beta_field (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    (beta R U η hmult).field =
      characterField (IsotypicStabilizerTraceR2.representation R U η).character := by
  change characterField (beta R U η hmult : originalLower U η → ℂ) = _
  rw [show (beta R U η hmult : originalLower U η → ℂ) =
    (betaRepresentation R U η).character from funext (beta_apply R U η hmult)]
  exact characterField_comp_eq_of_surjective
    (IsotypicStabilizerTraceR2.representation R U η).character
    (stabilizerEquivOriginal U η).symm (stabilizerEquivOriginal U η).symm.surjective

omit [Group.IsPerfect N] [Nontrivial V] [Representation.IsIrreducible R] in
theorem beta_field_bounds
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    η.field ≤ (beta R U η hmult).field ∧
      (beta R U η hmult).field ≤ characterField R.character ⊔ η.field := by
  rw [beta_field]
  exact IsotypicStabilizerTraceR2.field_bounds R U η hmult

theorem lowerRepresentation_original_character
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (m : originalLower U η) :
    (lowerRepresentation χ R hχ U η).character (originalLowerEmbedding χ R hχ U η m) =
      beta R U η hmult m := by
  rw [beta_apply]
  exact congrFun (congrArg Representation.character
    (lowerRepresentation_comp_original χ R hχ U η)) m

end Feit.SourceSelectorCoverR2
