import Feit.VirtualMultiplicity

/-!
# Twisting the extension inversely twists its quotient multiplicity

The normal intertwiner spaces are identified by their actual underlying
linear maps. The quotient Hom formula then gives the inverse twist, with
the orientation required in `exc:virtual-determinant`.
-/

noncomputable section
namespace Feit.VirtualMultiplicity

variable {K G V W : Type*} [Field K] [Group G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  (N : Subgroup G) [N.Normal]
  (R : Representation K G V) (S : Representation K G W) (ℓ : G ⧸ N →* Kˣ)

private theorem scalar_normal (n : N) : ℓ (QuotientGroup.mk' N (n : G)) = 1 := by
  have hn : QuotientGroup.mk' N (n : G) = 1 :=
    (QuotientGroup.eq_one_iff (n : G)).mpr n.property
  rw [hn, map_one]

/-- Inflate a quotient line and tensor it with the actual extension. -/
def twistExtension : Representation K G V :=
  WreathTensor.scalarTwist (ℓ.comp (QuotientGroup.mk' N)) R

/-- Forgetting the trivial normal scalar on an actual normal intertwiner. -/
def untwistMap (f : Space N (twistExtension N R ℓ) S) : Space N R S where
  toLinearMap := f.toLinearMap
  isIntertwining' n := by
    have hf := f.isIntertwining' n
    change f.toLinearMap.comp ((ℓ (QuotientGroup.mk' N (n : G)) : K) • R n) =
      (S n).comp f.toLinearMap at hf
    rw [scalar_normal, Units.val_one, one_smul] at hf
    exact hf

/-- Restoring the same trivial normal scalar. -/
def retwistMap (f : Space N R S) : Space N (twistExtension N R ℓ) S where
  toLinearMap := f.toLinearMap
  isIntertwining' n := by
    change f.toLinearMap.comp ((ℓ (QuotientGroup.mk' N (n : G)) : K) • R n) =
      (S n).comp f.toLinearMap
    rw [scalar_normal, Units.val_one, one_smul]
    exact f.isIntertwining' n

/-- The underlying Hom spaces agree by the identity on their linear maps. -/
def untwistHom : Space N (twistExtension N R ℓ) S ≃ₗ[K] Space N R S where
  toFun := untwistMap N R S ℓ
  invFun := retwistMap N R S ℓ
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem untwistHom_apply (f : Space N (twistExtension N R ℓ) S) (x : V) :
    untwistHom N R S ℓ f x = f x := rfl

/-- The genuine quotient Hom operator acquires the inverse quotient scalar. -/
theorem untwistHom_intertwines (q : G ⧸ N) (f : Space N (twistExtension N R ℓ) S) :
    untwistHom N R S ℓ (representation N (twistExtension N R ℓ) S q f) =
      ((ℓ q : K)⁻¹) • representation N R S q (untwistHom N R S ℓ f) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N q
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  change representation N (twistExtension N R ℓ) S (QuotientGroup.mk' N g) f x =
    ((ℓ (QuotientGroup.mk' N g) : K)⁻¹) •
      representation N R S (QuotientGroup.mk' N g) (untwistHom N R S ℓ f) x
  rw [representation_mk, representation_mk]
  change S g (f ((ℓ (QuotientGroup.mk' N g⁻¹) : K) • R g⁻¹ x)) = _
  rw [map_smul, map_smul, map_inv, map_inv, Units.val_inv_eq_inv_val]
  rfl

/-- Actual quotient representations are equivalent with the inverse line twist. -/
def twistRepresentationEquiv : Representation.Equiv
    (representation N (twistExtension N R ℓ) S)
    (WreathTensor.scalarTwist ℓ⁻¹ (representation N R S)) :=
  .mk (untwistHom N R S ℓ) (fun q => by
    apply LinearMap.ext
    intro f
    change untwistHom N R S ℓ (representation N (twistExtension N R ℓ) S q f) = _
    rw [untwistHom_intertwines]
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change ((ℓ q : K)⁻¹) • (representation N R S q (untwistHom N R S ℓ f)) x =
      ((ℓ⁻¹ q : K)) • (representation N R S q (untwistHom N R S ℓ f)) x
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val])

/-- Consequently the actual quotient character has the inverse twisting factor. -/
theorem character_twistExtension [FiniteDimensional K V] [FiniteDimensional K W]
    (q : G ⧸ N) :
    (representation N (twistExtension N R ℓ) S).character q =
      (ℓ q : K)⁻¹ * (representation N R S).character q := by
  rw [congrFun (Representation.char_iso (twistRepresentationEquiv N R S ℓ)) q]
  have hq : WreathTensor.scalarTwist ℓ⁻¹ (representation N R S) q =
      ((ℓ q : K)⁻¹) • representation N R S q := by
    apply LinearMap.ext
    intro f
    rw [WreathTensor.scalarTwist_apply]
    rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val]
    rfl
  change LinearMap.trace K _ (WreathTensor.scalarTwist ℓ⁻¹ (representation N R S) q) = _
  rw [hq, map_smul]
  rfl

end Feit.VirtualMultiplicity
