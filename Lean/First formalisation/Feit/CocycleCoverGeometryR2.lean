import Feit.CentralCocycleIntersection
import Feit.ConjugationImageTransport
import Feit.CyclotomicMatchedConstructor
import Feit.CharacterTransport

/-!
# Original subgroup and action coordinates on a cocycle cover

Auxiliary geometry for the final central cover in `duality_return.tex`.
All groups and maps are the existing finite central cocycle extension.
The original normal group, its literal intersection, and its entire original
conjugation image are retained through explicit isomorphisms.
-/

noncomputable section
namespace Feit.CocycleCoverGeometryR2
open CentralCocycleExtension

variable {A Z : Type*} [Group A] [CommGroup Z]
  (N : Subgroup A) [N.Normal]
  (α : NormalizedCentralCocycle (A ⧸ N) Z) (H : Subgroup A)

theorem geometry (hNH : N ⊔ H = ⊤)
    (hC : Subgroup.centralizer (N : Set A) ≤ H) (hM : N ⊓ H < N) :
    MatchedPairGeometry (normal N α) (lower N α H) where
  normal := inferInstance
  centralizer_le := centralizer_normal_le_lower N α H hC
  factor x := by
    have hx : x ∈ normal N α ⊔ lower N α H := by
      rw [normal_sup_lower N α H hNH]
      trivial
    obtain ⟨n, hn, h, hh, he⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    exact ⟨⟨n, hn⟩, ⟨h, hh⟩, he.symm⟩
  lower_proper := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro heq
    have hle : N ≤ H := by
      intro n hn
      have hp : normalInclusion N α ⟨n, hn⟩ ∈ normal N α ⊓ lower N α H := by
        rw [heq]
        exact ⟨⟨n, hn⟩, rfl⟩
      exact hp.2
    exact hM.ne (inf_eq_left.mpr hle)

/-- The cover intersection is identified with the literal original intersection. -/
def originalIntersectionEquiv :
    (normal N α ⊓ lower N α H : Subgroup (Extension N α)) ≃*
      (N ⊓ H : Subgroup A) where
  toFun x := ⟨x.val.base, normal_le_preimage N α x.property.1, x.property.2⟩
  invFun m := ⟨normalInclusion N α ⟨m.val, m.property.1⟩,
    ⟨⟨m.val, m.property.1⟩, rfl⟩, m.property.2⟩
  left_inv x := by
    apply Subtype.ext
    apply Extension.ext
    · obtain ⟨n, hn⟩ := x.property.1
      change 1 = x.val.scalar
      exact congrArg Extension.scalar hn
    · rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem originalIntersectionEquiv_base
    (x : (normal N α ⊓ lower N α H : Subgroup (Extension N α))) :
    (originalIntersectionEquiv N α H x : A) = x.val.base := rfl

theorem transported_action_image :
    (conjugationImage (normal N α)).map
      (MulAut.congr (normalEquiv N α).symm).toMonoidHom = conjugationImage N := by
  have he : (conjugationImage (normal N α)).map
      (MulAut.congr (normalEquiv N α).symm).toMonoidHom =
      ((conjugationAction N).comp (projection N α)).range := by
    apply conjugationImage_map_congr
    intro g n
    apply (normalEquiv N α).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    change (conjugationAction (normal N α) g n : Extension N α) =
      normalInclusion N α (conjugationAction N g.base ((normalEquiv N α).symm n))
    rw [← conjugation_normal]
    have hn := congrArg Subtype.val ((normalEquiv N α).apply_symm_apply n)
    change normalInclusion N α ((normalEquiv N α).symm n) = n.val at hn
    rw [hn]
    rfl
  rw [he]
  apply le_antisymm
  · rintro f ⟨x, rfl⟩
    exact ⟨x.base, rfl⟩
  · rintro f ⟨a, rfl⟩
    exact ⟨⟨1, a⟩, rfl⟩

def normalCharacter (χ : OrdinaryIrreducibleCharacter N) :
    OrdinaryIrreducibleCharacter (normal N α) :=
  χ.pullbackOfEquiv (normalEquiv N α).symm

def intersectionCharacter (β : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup A)) :
    OrdinaryIrreducibleCharacter (normal N α ⊓ lower N α H : Subgroup (Extension N α)) :=
  β.pullbackOfEquiv (originalIntersectionEquiv N α H)

@[simp] theorem intersectionCharacter_field
    (β : OrdinaryIrreducibleCharacter (N ⊓ H : Subgroup A)) :
    (intersectionCharacter N α H β).field = β.field :=
  β.pullback_field _ (originalIntersectionEquiv N α H).surjective

end Feit.CocycleCoverGeometryR2
