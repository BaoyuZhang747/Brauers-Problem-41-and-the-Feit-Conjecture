import Feit.ComponentMatchedAssembly
import Feit.AmbientWreathAction
import Feit.ComponentNormalizedEmbedding
import Feit.ComponentQuotientIdentification

/-! Actual ambient lifts of the normalized original action, and their quotient conjugation action. -/
noncomputable section
namespace Feit.ComponentMatchedAssembly.Preparation
open ComponentWreathEmbedding PermutationWreathProduct ComponentQuotientIdentification

variable {S T N : Type} [Group S] [Finite S] [IsSimpleGroup S]
  [Group T] [Finite T] [Group N] {n : ℕ}
  {C : UniversalPerfectCentralCover T S} {hna : ∃ x y : S, x*y ≠ y*x}
  {φ : N →* (Fin n → S)} {hc : φ.ker ≤ Subgroup.center N}
  {A : Subgroup (MulAut N)} {θ : OrdinaryIrreducibleCharacter N} {i₀ : Fin n}
  (D : Preparation C hna φ hc A θ i₀)

abbrev Ambient := PermutationWreathProduct D.sourcePair.ambient (MonoidHom.id (Equiv.Perm (Fin n)))
abbrev normalBase : Subgroup D.Ambient := baseSubgroup D.sourcePair.normal

instance normalBase_normal : D.normalBase.Normal := baseSubgroup_normal _ D.sourcePair.normal

/-- The actual normal-base projection, including source and normalization coordinates. -/
def baseCover : D.normalBase →* N :=
  (normalizedCover D.cover.projection D.coordinates).comp
    (normalCoordinates D.sourcePair.normal D.sourcePair.normalEquiv).toMonoidHom

theorem baseCover_surjective : Function.Surjective D.baseCover :=
  (normalizedCover_surjective D.cover.projection D.cover.surjective D.coordinates).comp
    (normalCoordinates D.sourcePair.normal D.sourcePair.normalEquiv).surjective

def normalizedEmbedding : A →* PermutationWreathProduct (MulAut T) (MonoidHom.id (Equiv.Perm (Fin n))) :=
  normalizedHom (restrictedWreath C hna D.cover.projection φ hc D.compatible A) D.coordinates

theorem normalizedEmbedding_injective : Function.Injective D.normalizedEmbedding :=
  normalized_embedding_injective C hna D.cover.projection D.cover.surjective φ hc D.compatible A D.coordinates

def ambientAction : D.Ambient →* PermutationWreathProduct (MulAut T) (MonoidHom.id (Equiv.Perm (Fin n))) :=
  D.sourcePair.ambientWreathAction (Fin n)

theorem normalizedEmbedding_range_le : D.normalizedEmbedding.range ≤ D.ambientAction.range := by
  rw [ambientAction, D.sourcePair.ambientWreathAction_range]
  exact D.normalized_action_range

/-- Every original automorphism has an actual lift in the source ambient wreath group. -/
theorem exists_ambient_lift (a : A) : ∃ g : D.Ambient, D.ambientAction g = D.normalizedEmbedding a :=
  D.normalizedEmbedding_range_le ⟨a, rfl⟩

include D in
theorem baseCover_conjugation_of_lift (g : D.Ambient) (a : A)
    (hg : D.ambientAction g = D.normalizedEmbedding a) (b : D.normalBase) :
    D.baseCover (conjugationAction D.normalBase g b) = (a : MulAut N) (D.baseCover b) := by
  change normalizedCover D.cover.projection D.coordinates
    (normalCoordinates D.sourcePair.normal D.sourcePair.normalEquiv (conjugationAction D.normalBase g b)) = _
  rw [D.sourcePair.ambientWreathAction_conjugation]
  change normalizedCover D.cover.projection D.coordinates
    (coordinateAction (D.ambientAction g) (normalCoordinates D.sourcePair.normal D.sourcePair.normalEquiv b)) = _
  rw [hg]
  exact normalized_cover_equivariant C hna D.cover.projection D.cover.surjective
    φ hc D.compatible A D.coordinates a _

variable {Q : Type*} [Group Q] (q : D.Ambient →* Q) [(D.normalBase.map q).Normal]
  (hker : (q.subgroupMap D.normalBase).ker = D.baseCover.ker)

/-- The action of a lifted ambient element on the identified quotient normal
group is exactly the prescribed original automorphism. -/
theorem quotient_action_of_lift (g : D.Ambient) (a : A)
    (hg : D.ambientAction g = D.normalizedEmbedding a) :
    MulAut.congr (imageEquiv D.normalBase q D.baseCover D.baseCover_surjective hker)
      (conjugationAction (D.normalBase.map q) (q g)) = (a : MulAut N) := by
  apply MulEquiv.ext
  intro t
  obtain ⟨b, rfl⟩ := D.baseCover_surjective t
  rw [← imageEquiv_apply D.normalBase q D.baseCover D.baseCover_surjective hker b]
  change imageEquiv D.normalBase q D.baseCover D.baseCover_surjective hker
    (conjugationAction (D.normalBase.map q) (q g)
      ((imageEquiv D.normalBase q D.baseCover D.baseCover_surjective hker).symm
        (imageEquiv D.normalBase q D.baseCover D.baseCover_surjective hker (q.subgroupMap D.normalBase b)))) = _
  rw [MulEquiv.symm_apply_apply, imageEquiv_conjugation, imageEquiv_apply]
  exact D.baseCover_conjugation_of_lift g a hg b

/-- The quotient ambient conjugation image contains the entire original A.
This is the exact input to the final full inverse-image restriction. -/
theorem original_action_le_quotient_image :
    A ≤ (conjugationImage (D.normalBase.map q)).map
      (MulAut.congr (imageEquiv D.normalBase q D.baseCover D.baseCover_surjective hker)).toMonoidHom := by
  intro a ha
  obtain ⟨g, hg⟩ := D.exists_ambient_lift ⟨a, ha⟩
  exact ⟨conjugationAction (D.normalBase.map q) (q g), ⟨q g, rfl⟩,
    D.quotient_action_of_lift q hker g ⟨a, ha⟩ hg⟩

end Feit.ComponentMatchedAssembly.Preparation
