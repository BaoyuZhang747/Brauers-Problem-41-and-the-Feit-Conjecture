import Feit.SkewLeviPointCondition
import Feit.SkewLeviFiberEquiv

/-! Transport to the original ambient group using only the given action on H
and the chosen quotient generator. The existing fixed-point embedding and
ambient operators are retained exactly. -/

noncomputable section
namespace Feit.SkewLeviOriginalAction
open SkewFixedPoints SkewFixedPointAction

variable {A X : Type*} [Group A] [Group X]
variable (N : Subgroup A) [N.Normal] (B : Subgroup A)
  {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r) (e : N ≃* fixedSubgroup D.F)
variable (hK : ∀ h : H, ∀ n : N,
    D.K h (e n).val = (e (conjugationAction N h.val.val n)).val)
  (ha : ∀ n : N, D.ψ (e n).val = (e (conjugationAction N a.val n)).val)

def givenAction : B →* MulAut (fixedSubgroup D.F) :=
  (MulAut.congr e).toMonoidHom.comp (SkewLeviFiberProduct.action N B)

include hK in
theorem givenAction_subgroup : (givenAction N B D e).comp H.subtype = D.fixedK := by
  apply MonoidHom.ext
  intro h
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  have he := hK h (e.symm x)
  rw [e.apply_symm_apply] at he
  exact he.symm

include ha in
theorem givenAction_generator : givenAction N B D e a = D.fixedGenerator := by
  apply MulEquiv.ext
  intro x
  apply Subtype.ext
  have he := ha (e.symm x)
  rw [e.apply_symm_apply] at he
  exact he.symm

include hK ha in
/-- Equality of the entire action is derived from the genuine cyclic extension. -/
theorem fixedAction_eq : D.fixedAction = givenAction N B D e :=
  D.fixedAction_eq _ (givenAction_subgroup N B D e hK) (givenAction_generator N B D e ha)

include hK ha in
theorem fixedAction_transport (b : B) (n : N) :
    D.fixedAction b (e n) = e (conjugationAction N b.val n) := by
  rw [fixedAction_eq N B D e hK ha]
  change e (conjugationAction N b.val (e.symm (e n))) = _
  rw [e.symm_apply_apply]

include hK ha in
theorem conjugation_power (i : ℕ) (n : N) :
    (e (conjugationAction N (a.val ^ i) n)).val = D.ψ^[i] (e n).val := by
  have ht := fixedAction_transport N B D e hK ha (a ^ i) n
  rw [map_pow, D.fixedAction_generator, D.fixedGenerator_pow] at ht
  have hv := congrArg Subtype.val ht
  rw [D.fixedPsi_iterate] at hv
  exact hv.symm

/-- Actual semidirect groups are identified using the proved action equality. -/
def semidirectEquiv : (N ⋊[SkewLeviFiberProduct.action N B] B) ≃* D.Semidirect :=
  SemidirectProduct.congr e (MulEquiv.refl B) (fun b => by
    apply MulEquiv.ext
    intro n
    exact (fixedAction_transport N B D e hK ha b n).symm)

@[simp] theorem semidirectEquiv_left (g : N ⋊[SkewLeviFiberProduct.action N B] B) :
    (semidirectEquiv N B D e hK ha g).left = e g.left := rfl

@[simp] theorem semidirectEquiv_right (g : N ⋊[SkewLeviFiberProduct.action N B] B) :
    (semidirectEquiv N B D e hK ha g).right = g.right := rfl

def fiberToSkew : SkewLeviFiberProduct.Fiber N B ≃* D.Semidirect :=
  (SkewLeviFiberProduct.equivalence N B).symm.trans (semidirectEquiv N B D e hK ha)

/-- The same constructed operators, acting on the original fibre product. -/
def action : SkewLeviFiberProduct.Fiber N B →* Equiv.Perm (Fin (r + 1) → X) :=
  D.semidirectAction.comp (fiberToSkew N B D e hK ha).toMonoidHom

@[simp] theorem action_apply (g : SkewLeviFiberProduct.Fiber N B) (x : Fin (r + 1) → X) :
    action N B D e hK ha g x =
      D.fixedEmbedding (e ((SkewLeviFiberProduct.equivalence N B).symm g).left) *
        D.ambientAction g.val.2 x := rfl

theorem action_of_semidirect (g : N ⋊[SkewLeviFiberProduct.action N B] B)
    (x : Fin (r + 1) → X) :
    action N B D e hK ha (SkewLeviFiberProduct.equivalence N B g) x =
      D.fixedEmbedding (e g.left) * D.ambientAction g.right x := by
  rw [action_apply, MulEquiv.symm_apply_apply]
  rfl

theorem action_pointCondition (U : Subgroup X)
    (hU : ∀ h : H, ∀ x ∈ U, D.K h x ∈ U)
    (g : SkewLeviFiberProduct.Fiber N B) (x : Fin (r + 1) → X)
    (hx : D.pointCondition U x) : D.pointCondition U (action N B D e hK ha g x) :=
  D.semidirectAction_pointCondition U hU (fiberToSkew N B D e hK ha g) x hx

end Feit.SkewLeviOriginalAction
