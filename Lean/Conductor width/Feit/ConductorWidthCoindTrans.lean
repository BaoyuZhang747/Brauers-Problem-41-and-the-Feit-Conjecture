import Feit.PrimitiveConvention

/-! Transitivity of the actual equivariant-function coinduction model.
This supplies induction in stages for the primitive product proof. -/

noncomputable section
namespace Feit.ConductorWidth

variable {K G H L V : Type*} [CommRing K] [Monoid G] [Monoid H] [Monoid L]
  [AddCommGroup V] [Module K V]
  (φ : G →* H) (ψ : H →* L) (ρ : Representation K G V)

def coindTransForward :
    Representation.coindV ψ (Representation.coind φ ρ) →ₗ[K]
      Representation.coindV (ψ.comp φ) ρ where
  toFun F := ⟨fun y => (F.val y).val 1, by
    intro g y
    have h := congrArg (fun f : Representation.coindV φ ρ => f.val 1)
      (F.property (φ g) y)
    change (F.val (ψ (φ g) * y)).val 1 = (F.val y).val (1 * φ g) at h
    rw [one_mul] at h
    exact h.trans (by simpa only [mul_one] using (F.val y).property g 1)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coindTransBackward :
    Representation.coindV (ψ.comp φ) ρ →ₗ[K]
      Representation.coindV ψ (Representation.coind φ ρ) where
  toFun f := ⟨fun y => ⟨fun x => f.val (ψ x * y), by
    intro g x
    change f.val (ψ (φ g * x) * y) = ρ g (f.val (ψ x * y))
    simpa only [map_mul, mul_assoc, MonoidHom.comp_apply] using f.property g (ψ x * y)⟩, by
    intro h y
    apply Subtype.ext
    funext x
    change f.val (ψ x * (ψ h * y)) = f.val (ψ (x * h) * y)
    rw [map_mul, mul_assoc]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coindTransEquiv :
    Representation.Equiv (Representation.coind ψ (Representation.coind φ ρ))
      (Representation.coind (ψ.comp φ) ρ) where
  toLinearEquiv := {
    toLinearMap := coindTransForward φ ψ ρ
    invFun := coindTransBackward φ ψ ρ
    left_inv F := by
      apply Subtype.ext
      funext y
      apply Subtype.ext
      funext x
      change (F.val (ψ x * y)).val 1 = (F.val y).val x
      have h := congrArg (fun f : Representation.coindV φ ρ => f.val 1) (F.property x y)
      change (F.val (ψ x * y)).val 1 = (F.val y).val (1 * x) at h
      simpa only [one_mul] using h
    right_inv f := by
      apply Subtype.ext
      funext y
      change f.val (ψ 1 * y) = f.val y
      rw [map_one, one_mul] }
  isIntertwining' l := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext y
    rfl

end Feit.ConductorWidth
