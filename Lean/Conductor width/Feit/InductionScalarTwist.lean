import Feit.FiniteIndexInductionEquiv
import Feit.OrdinaryTwistDeterminant

/-!
# Scalar twisting commutes with actual induction

The coinduction map multiplies an equivariant function at g by the inverse line
value at g. Its explicit inverse and intertwining law give the actual induction
equivalence at finite index, over arbitrary characteristic.
-/

noncomputable section
namespace Feit.InductionScalarTwist

open Representation WreathTensor

variable {K G H V W : Type*} [Field K] [Group G] [Group H]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Apply the same scalar twist to both sides of an actual equivalence. -/
def mapEquiv (ℓ : G →* Kˣ) {X : Representation K G V} {Y : Representation K G W}
    (e : Equiv X Y) : Equiv (scalarTwist ℓ X) (scalarTwist ℓ Y) where
  __ := e.toLinearEquiv
  isIntertwining' g := by
    apply LinearMap.ext
    intro v
    change e.toLinearEquiv ((ℓ g : K) • X g v) =
      (ℓ g : K) • Y g (e.toLinearEquiv v)
    rw [map_smul]
    exact congrArg ((ℓ g : K) • ·) (LinearMap.congr_fun (e.isIntertwining' g) v)

/-- The explicit scalar change of an equivariant function in coinduction. -/
def coinductionEquiv (φ : H →* G) (X : Representation K H V) (ℓ : G →* Kˣ) :
    Equiv (coind φ (scalarTwist (ℓ.comp φ) X)) (scalarTwist ℓ (coind φ X)) where
  toLinearEquiv :=
    { toFun := fun f => ⟨fun g => (ℓ g : K)⁻¹ • f.val g, by
        intro h g
        change (ℓ (φ h * g) : K)⁻¹ • f.val (φ h * g) = X h ((ℓ g : K)⁻¹ • f.val g)
        rw [f.property]
        simp [scalarTwist_apply, map_mul, map_smul, smul_smul, mul_comm]⟩
      invFun := fun f => ⟨fun g => (ℓ g : K) • f.val g, by
        intro h g
        change (ℓ (φ h * g) : K) • f.val (φ h * g) =
          scalarTwist (ℓ.comp φ) X h ((ℓ g : K) • f.val g)
        rw [f.property]
        simp [scalarTwist_apply, map_mul, map_smul, smul_smul, mul_comm]⟩
      left_inv := by intro f; apply Subtype.ext; funext g; simp
      right_inv := by intro f; apply Subtype.ext; funext g; simp
      map_add' := by intro f h; apply Subtype.ext; funext g; simp [smul_add]
      map_smul' := by
        intro a f
        apply Subtype.ext
        funext g
        simp [smul_smul, mul_comm] }
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    change (ℓ x : K)⁻¹ • f.val (x * g) =
      (ℓ g : K) • ((ℓ (x * g) : K)⁻¹ • f.val (x * g))
    simp [map_mul, smul_smul, mul_comm]

/-- The actual finite-index induced representations are equivalent after twisting. -/
def inductionEquiv (H : Subgroup G) [H.FiniteIndex]
    (X : Representation K H V) (ℓ : G →* Kˣ) :
    Equiv (ind H.subtype (scalarTwist (ℓ.comp H.subtype) X))
      (scalarTwist ℓ (ind H.subtype X)) :=
  (FiniteIndexInductionEquiv.equiv H _).trans
    ((coinductionEquiv H.subtype X ℓ).trans
      (mapEquiv ℓ (FiniteIndexInductionEquiv.equiv H X).symm))

end Feit.InductionScalarTwist
