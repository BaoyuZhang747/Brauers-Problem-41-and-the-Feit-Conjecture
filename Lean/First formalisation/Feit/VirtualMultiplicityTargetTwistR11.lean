import Feit.VirtualMultiplicityTwistCharacter

/-! Twisting the target, rather than the source, in the actual quotient Hom
representation. This is the signed virtual-input seam for exc:coprime-virtual. -/
noncomputable section
namespace Feit.VirtualMultiplicityTargetTwistR11
open VirtualMultiplicity
variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal]
  (R : Representation K G V) (S : Representation K G W) (ℓ : G ⧸ N →* Kˣ)

theorem normal_scalar (n : N) : ℓ (QuotientGroup.mk' N (n : G)) = 1 := by
  have hn : QuotientGroup.mk' N (n : G) = 1 :=
    (QuotientGroup.eq_one_iff (n : G)).mpr n.property
  rw [hn, map_one]

/-- Identity on the actual underlying normal-intertwiner maps. -/
def spaceEquiv : Space N R (twistExtension N S ℓ) ≃ₗ[K] Space N R S where
  toFun f := {
    toLinearMap := f.toLinearMap
    isIntertwining' := fun n => by
      have hf := f.isIntertwining' n
      change f.toLinearMap.comp (R n) =
        ((ℓ (QuotientGroup.mk' N (n : G)) : K) • S n).comp f.toLinearMap at hf
      rw [normal_scalar, Units.val_one, one_smul] at hf
      exact hf }
  invFun f := {
    toLinearMap := f.toLinearMap
    isIntertwining' := fun n => by
      change f.toLinearMap.comp (R n) =
        ((ℓ (QuotientGroup.mk' N (n : G)) : K) • S n).comp f.toLinearMap
      rw [normal_scalar, Units.val_one, one_smul]
      exact f.isIntertwining' n }
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem spaceEquiv_intertwines (q : G ⧸ N) (f : Space N R (twistExtension N S ℓ)) :
    spaceEquiv N R S ℓ (representation N R (twistExtension N S ℓ) q f) =
      (ℓ q : K) • representation N R S q (spaceEquiv N R S ℓ f) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change representation N R (twistExtension N S ℓ) (QuotientGroup.mk' N g) f x =
    (ℓ (QuotientGroup.mk' N g) : K) •
      representation N R S (QuotientGroup.mk' N g) (spaceEquiv N R S ℓ f) x
  rw [representation_mk, representation_mk]
  rfl

def representationEquiv : Representation.Equiv
    (representation N R (twistExtension N S ℓ))
    (WreathTensor.scalarTwist ℓ (representation N R S)) :=
  .mk (spaceEquiv N R S ℓ) (fun q => by
    apply LinearMap.ext
    intro f
    exact spaceEquiv_intertwines N R S ℓ q f)

theorem character_targetTwist [FiniteDimensional K V] [FiniteDimensional K W]
    (q : G ⧸ N) :
    (representation N R (twistExtension N S ℓ)).character q =
      (ℓ q : K) * (representation N R S).character q := by
  rw [congrFun (Representation.char_iso (representationEquiv N R S ℓ)) q]
  change LinearMap.trace K _ ((ℓ q : K) • representation N R S q) = _
  rw [map_smul]
  rfl

end Feit.VirtualMultiplicityTargetTwistR11
