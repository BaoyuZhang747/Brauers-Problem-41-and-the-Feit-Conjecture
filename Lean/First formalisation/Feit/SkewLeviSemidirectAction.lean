import Feit.SkewLeviAmbientPower

/-! The literal semidirect action on all group-point tuples in the skew construction.
No action on an algebraic variety or cohomology is asserted here. -/

noncomputable section
namespace Feit.SkewFixedPointAction.Data
open SkewFixedPoints

variable {B X : Type*} [Group B] [Group X]
variable {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r)

abbrev Semidirect := fixedSubgroup D.F ⋊[D.fixedAction] B

/-- The actual fixed-point embedding into the full product. -/
def fixedEmbedding : fixedSubgroup D.F →* (Fin (r + 1) → X) :=
  D.skewGroup.subtype.comp D.skewEquiv.toMonoidHom

@[simp] theorem fixedEmbedding_apply (n : fixedSubgroup D.F) (i : Fin (r + 1)) :
    D.fixedEmbedding n i = D.ψ^[i.val] n.val := rfl

theorem fixedEmbedding_fixed (n : fixedSubgroup D.F) :
    skewF r D.sigma D.ψ (D.fixedEmbedding n) = D.fixedEmbedding n :=
  (D.skewEquiv n).property

theorem fixedEmbedding_equivariant (b : B) (n : fixedSubgroup D.F) :
    D.ambientAction b (D.fixedEmbedding n) = D.fixedEmbedding (D.fixedAction b n) :=
  D.ambientAction_orbitTuple b n

/-- Left multiplication by the fixed tuple followed by the actual B automorphism. -/
def semidirectAction : D.Semidirect →* Equiv.Perm (Fin (r + 1) → X) where
  toFun g :=
    { toFun x := D.fixedEmbedding g.left * D.ambientAction g.right x
      invFun x := (D.ambientAction g.right).symm ((D.fixedEmbedding g.left)⁻¹ * x)
      left_inv x := by simp only [inv_mul_cancel_left, MulEquiv.symm_apply_apply]
      right_inv x := by simp only [MulEquiv.apply_symm_apply, mul_inv_cancel_left] }
  map_one' := by ext x i; simp
  map_mul' g h := by
    apply Equiv.ext
    intro x
    change D.fixedEmbedding (g.left * D.fixedAction g.right h.left) *
        D.ambientAction (g.right * h.right) x =
      D.fixedEmbedding g.left * D.ambientAction g.right
        (D.fixedEmbedding h.left * D.ambientAction h.right x)
    rw [map_mul, map_mul, map_mul, D.fixedEmbedding_equivariant]
    exact mul_assoc _ _ _

@[simp] theorem semidirectAction_apply (g : D.Semidirect) (x : Fin (r + 1) → X) :
    D.semidirectAction g x = D.fixedEmbedding g.left * D.ambientAction g.right x := rfl

theorem semidirectAction_commutes_skewF (g : D.Semidirect) (x : Fin (r + 1) → X) :
    skewF r D.sigma D.ψ (D.semidirectAction g x) =
      D.semidirectAction g (skewF r D.sigma D.ψ x) := by
  rw [semidirectAction_apply, map_mul, D.fixedEmbedding_fixed, D.ambientAction_commutes_skewF]
  rfl

/-- The Lang element transforms only by the B-coordinate automorphism. -/
theorem semidirectAction_lang (g : D.Semidirect) (x : Fin (r + 1) → X) :
    (D.semidirectAction g x)⁻¹ * skewF r D.sigma D.ψ (D.semidirectAction g x) =
      D.ambientAction g.right (x⁻¹ * skewF r D.sigma D.ψ x) := by
  rw [D.semidirectAction_commutes_skewF]
  simp only [semidirectAction_apply, mul_inv_rev, map_mul, map_inv, mul_assoc,
    inv_mul_cancel_left]

theorem semidirect_finite [Finite B] [Finite (fixedSubgroup D.F)] : Finite D.Semidirect :=
  Finite.of_equiv (fixedSubgroup D.F × B) SemidirectProduct.equivProd.symm

end Feit.SkewFixedPointAction.Data
