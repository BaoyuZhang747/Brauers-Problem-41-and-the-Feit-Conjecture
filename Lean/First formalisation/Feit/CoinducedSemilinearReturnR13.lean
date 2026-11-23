import Feit.CoefficientSemilinearReturn
import Mathlib.RepresentationTheory.Coinduced

/-! The same coefficient-field semilinear map acts pointwise on the actual
coinduced carrier. No automorphism of the ambient complex field is used. -/
noncomputable section
namespace Feit.CoinducedSemilinearReturnR13

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K G H V : Type*} [Field K] [Group G] [Group H]
  [AddCommGroup V] [Module K V]
  (γ : K ≃+* K) (T : V ≃ₛₗ[RingHomClass.toRingHom γ] V)

def pointwise : (H → V) ≃ₛₗ[RingHomClass.toRingHom γ] (H → V) where
  toFun f x := T (f x)
  invFun f x := T.symm (f x)
  left_inv f := by funext x; exact T.symm_apply_apply (f x)
  right_inv f := by funext x; exact T.apply_symm_apply (f x)
  map_add' f g := by funext x; exact T.map_add (f x) (g x)
  map_smul' c f := by funext x; exact T.map_smulₛₗ c (f x)

theorem pointwise_apply (f : H → V) (x : H) :
    pointwise γ T f x = T (f x) := rfl

variable (φ : G →* H) (ρ : Representation K G V)
  (hT : ∀ g v, T (ρ g v) = ρ g (T v))

include hT in
theorem pointwise_mem {f : H → V} (hf : f ∈ Representation.coindV φ ρ) :
    pointwise γ T f ∈ Representation.coindV φ ρ := by
  intro g x
  change T (f (φ g * x)) = ρ g (T (f x))
  rw [hf g x, hT]

include hT in
theorem pointwise_symm_mem {f : H → V} (hf : f ∈ Representation.coindV φ ρ) :
    (pointwise γ T).symm f ∈ Representation.coindV φ ρ := by
  intro g x
  change T.symm (f (φ g * x)) = ρ g (T.symm (f x))
  apply T.injective
  rw [T.apply_symm_apply, hT, T.apply_symm_apply]
  exact hf g x

def coindEquiv : Representation.coindV φ ρ ≃ₛₗ[RingHomClass.toRingHom γ]
    Representation.coindV φ ρ where
  toFun f := ⟨pointwise γ T f.val, pointwise_mem γ T φ ρ hT f.property⟩
  invFun f := ⟨(pointwise γ T).symm f.val, pointwise_symm_mem γ T φ ρ hT f.property⟩
  left_inv f := by
    apply Subtype.ext
    exact (pointwise γ T).symm_apply_apply f.val
  right_inv f := by
    apply Subtype.ext
    exact (pointwise γ T).apply_symm_apply f.val
  map_add' f g := by
    apply Subtype.ext
    exact (pointwise γ T).map_add f.val g.val
  map_smul' c f := by
    apply Subtype.ext
    exact (pointwise γ T).map_smulₛₗ c f.val

theorem coindEquiv_apply (f : Representation.coindV φ ρ) (x : H) :
    (coindEquiv γ T φ ρ hT f).val x = T (f.val x) := rfl

theorem coindEquiv_right (h : H) (f : Representation.coindV φ ρ) :
    coindEquiv γ T φ ρ hT (Representation.coind φ ρ h f) =
      Representation.coind φ ρ h (coindEquiv γ T φ ρ hT f) := by
  apply Subtype.ext
  rfl

end Feit.CoinducedSemilinearReturnR13
