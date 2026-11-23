import Feit.SourceSelectorSubspaceR2
import Feit.CyclotomicMatchedConstructor

/-! Exact original-character and subgroup identifications for the selector
cover. The normal character and the intersection character are transported
from the original χ and the constructed original β, and their fields are
preserved. This prepares the literal matched-pair constructor without
assuming its coefficient-return clause. -/

noncomputable section
namespace Feit.SourceSelectorCoverR2

open SelectorStabilizerGeometryR2

set_option maxHeartbeats 800000

variable {N V : Type} [Group N] [Finite N] [Group.IsPerfect N]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
  (χ : Irr N) (R : Representation ℂ N V) [Representation.IsIrreducible R]
  (hχ : ∀ n, R.character n = χ n) (U : Subgroup N) (η : Irr U)

def normalEquiv : N ≃* normal χ R hχ :=
  (baseNormalEquiv χ).trans
    (CentralCocycleExtension.normalEquiv (baseNormal χ) (cocycle χ R hχ))

@[simp] theorem normalEquiv_val (n : N) :
    (normalEquiv χ R hχ n : Cover χ R hχ) = embedding χ R hχ n := rfl

def intersectionEquiv : originalLower U η ≃*
    (normal χ R hχ ⊓ lower χ R hχ U η : Subgroup (Cover χ R hχ)) :=
  ((originalLower U η).equivMapOfInjective (embedding χ R hχ) (embedding_injective χ R hχ)).trans
    (MulEquiv.subgroupCongr (normal_inf_lower χ R hχ U η).symm)

@[simp] theorem intersectionEquiv_val (m : originalLower U η) :
    (intersectionEquiv χ R hχ U η m : Cover χ R hχ) = embedding χ R hχ m.val := rfl

def normalCharacter : OrdinaryIrreducibleCharacter (normal χ R hχ) :=
  χ.realization.pullbackOfEquiv (normalEquiv χ R hχ).symm

@[simp] theorem normalCharacter_apply (n : normal χ R hχ) :
    (normalCharacter χ R hχ).character n = χ ((normalEquiv χ R hχ).symm n) :=
  congrFun χ.realization_character _

@[simp] theorem normalCharacter_field : (normalCharacter χ R hχ).field = χ.field :=
  (χ.realization.pullback_field _ (normalEquiv χ R hχ).symm.surjective).trans χ.realization_field

def intersectionCharacter
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    OrdinaryIrreducibleCharacter (normal χ R hχ ⊓ lower χ R hχ U η : Subgroup (Cover χ R hχ)) :=
  (beta R U η hmult).realization.pullbackOfEquiv (intersectionEquiv χ R hχ U η).symm

@[simp] theorem intersectionCharacter_apply
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (m : (normal χ R hχ ⊓ lower χ R hχ U η : Subgroup (Cover χ R hχ))) :
    (intersectionCharacter χ R hχ U η hmult).character m =
      beta R U η hmult ((intersectionEquiv χ R hχ U η).symm m) :=
  congrFun (beta R U η hmult).realization_character _

@[simp] theorem intersectionCharacter_field
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1) :
    (intersectionCharacter χ R hχ U η hmult).field = (beta R U η hmult).field :=
  ((beta R U η hmult).realization.pullback_field _
    (intersectionEquiv χ R hχ U η).symm.surjective).trans (beta R U η hmult).realization_field

theorem upper_affords_normal (n : normal χ R hχ) :
    (representation χ R hχ).character n.val = (normalCharacter χ R hχ).character n := by
  obtain ⟨m, rfl⟩ := (normalEquiv χ R hχ).surjective n
  rw [normalCharacter_apply, MulEquiv.symm_apply_apply]
  change LinearMap.trace ℂ V (representation χ R hχ (embedding χ R hχ m)) = χ m
  rw [representation_embedding]
  exact hχ m

theorem lower_affords_intersection
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (m : (normal χ R hχ ⊓ lower χ R hχ U η : Subgroup (Cover χ R hχ))) :
    (lowerRepresentation χ R hχ U η).character ⟨m.val, m.property.2⟩ =
      (intersectionCharacter χ R hχ U η hmult).character m := by
  obtain ⟨n, rfl⟩ := (intersectionEquiv χ R hχ U η).surjective m
  rw [intersectionCharacter_apply, MulEquiv.symm_apply_apply]
  exact lowerRepresentation_original_character χ R hχ U η hmult n

theorem geometry
    (hproduct : SelectorAutomorphismGeometryR2.InnerProduct
      (automorphisms χ) (lowerAutomorphisms χ U η))
    (hproper : originalLower U η < ⊤) :
    MatchedPairGeometry (normal χ R hχ) (lower χ R hχ U η) := {
  normal := inferInstance
  centralizer_le := centralizer_le_lower χ R hχ U η
  factor x := by
    have hx : x ∈ normal χ R hχ ⊔ lower χ R hχ U η := by
      rw [normal_sup_lower χ R hχ U η hproduct]
      trivial
    obtain ⟨n, hn, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    exact ⟨⟨n, hn⟩, ⟨h, hh⟩, he.symm⟩
  lower_proper := intersection_proper χ R hχ U η hproper }

theorem transported_action_image :
    (conjugationImage (normal χ R hχ)).map
      (MulAut.congr (normalEquiv χ R hχ).symm).toMonoidHom = automorphisms χ := by
  rw [conjugationImage_map_congr (normal χ R hχ) (normalEquiv χ R hχ).symm
    (action χ R hχ) ?_]
  · exact action_range χ R hχ
  · intro g n
    obtain ⟨m, rfl⟩ := (normalEquiv χ R hχ).surjective n
    rw [MulEquiv.symm_apply_apply]
    apply (normalEquiv χ R hχ).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    exact conjugation_embedding χ R hχ g m

theorem source_field_inclusion
    (hmult : characterInnerProduct (η : U → ℂ) (R.character ∘ U.subtype) = 1)
    (hfield : χ.field ≤ (beta R U η hmult).field) :
    (normalCharacter χ R hχ).field ≤ (intersectionCharacter χ R hχ U η hmult).field := by
  simpa only [normalCharacter_field, intersectionCharacter_field] using hfield

end Feit.SourceSelectorCoverR2
