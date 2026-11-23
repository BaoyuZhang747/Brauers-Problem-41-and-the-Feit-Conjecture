import Feit.SkewLeviPointCondition

/-! The actual coset set in the skew Lang condition. No normality of the radical,
F-stability of the radical, algebraic quotient, or cohomology is assumed. -/

noncomputable section
namespace Feit.SkewFixedPointAction.Data
open SkewFixedPoints

variable {B X : Type*} [Group B] [Group X]
variable {H : Subgroup B} [H.Normal] {a : B} {r : ℕ}
variable (D : Data (X := X) H a r) (U : Subgroup X)

/-- The cosets x U^(r+1), with multiplication by U on the right. -/
abbrev Cosets := (Fin (r + 1) → X) ⧸ D.uniformSubgroup U

theorem pointCondition_of_leftRel {x y : Fin (r + 1) → X}
    (hxy : QuotientGroup.leftRel (D.uniformSubgroup U) x y)
    (hx : D.pointCondition U x) : D.pointCondition U y := by
  have hw := D.pointCondition_mul_right U x
    ⟨x⁻¹ * y, QuotientGroup.leftRel_apply.mp hxy⟩ hx
  simpa only [mul_inv_cancel_left] using hw

theorem pointCondition_leftRel_iff {x y : Fin (r + 1) → X}
    (hxy : QuotientGroup.leftRel (D.uniformSubgroup U) x y) :
    D.pointCondition U x ↔ D.pointCondition U y :=
  ⟨D.pointCondition_of_leftRel U hxy,
    D.pointCondition_of_leftRel U ((QuotientGroup.leftRel _).symm hxy)⟩

/-- The literal Lang condition is independent of the chosen coset representative. -/
def cosetCondition : D.Cosets U → Prop :=
  Quotient.lift (D.pointCondition U) (fun _ _ h => propext (D.pointCondition_leftRel_iff U h))

@[simp] theorem cosetCondition_mk (x : Fin (r + 1) → X) :
    D.cosetCondition U (Quotient.mk'' x) ↔ D.pointCondition U x := Iff.rfl

/-- The set of actual cosets satisfying the source condition. -/
abbrev PointCosets := {q : D.Cosets U // D.cosetCondition U q}

def pointCosetMk (x : Fin (r + 1) → X) (hx : D.pointCondition U x) : D.PointCosets U :=
  ⟨Quotient.mk'' x, hx⟩

theorem pointCosetMk_surjective :
    Function.Surjective (fun x : {x // D.pointCondition U x} => D.pointCosetMk U x.val x.property) := by
  rintro ⟨q, hq⟩
  induction q using Quotient.inductionOn with
  | h x => exact ⟨⟨x, hq⟩, rfl⟩

variable (hU : ∀ h : H, ∀ x ∈ U, D.K h x ∈ U)

include hU in
theorem semidirectAction_leftRel (g : D.Semidirect) {x y : Fin (r + 1) → X}
    (hxy : QuotientGroup.leftRel (D.uniformSubgroup U) x y) :
    QuotientGroup.leftRel (D.uniformSubgroup U)
      (D.semidirectAction g x) (D.semidirectAction g y) := by
  apply QuotientGroup.leftRel_apply.mpr
  have h := D.ambientAction_preserves U hU g.right (x⁻¹ * y)
    (QuotientGroup.leftRel_apply.mp hxy)
  simpa only [semidirectAction_apply, mul_inv_rev, map_mul, map_inv,
    mul_assoc, inv_mul_cancel_left] using h

/-- The full semidirect action descends to the actual coset set. -/
def cosetAction : D.Semidirect →* Equiv.Perm (D.Cosets U) where
  toFun g :=
    { toFun := Quotient.map' (D.semidirectAction g) (fun _ _ => D.semidirectAction_leftRel U hU g)
      invFun := Quotient.map' (D.semidirectAction g⁻¹) (fun _ _ => D.semidirectAction_leftRel U hU g⁻¹)
      left_inv q := by
        induction q using Quotient.inductionOn with
        | h x =>
          change Quotient.mk'' (D.semidirectAction g⁻¹ (D.semidirectAction g x)) = Quotient.mk'' x
          rw [map_inv]
          exact congrArg (fun z : Fin (r + 1) → X => (Quotient.mk'' z : D.Cosets U))
            ((D.semidirectAction g).symm_apply_apply x)
      right_inv q := by
        induction q using Quotient.inductionOn with
        | h x =>
          change Quotient.mk'' (D.semidirectAction g (D.semidirectAction g⁻¹ x)) = Quotient.mk'' x
          rw [map_inv]
          exact congrArg (fun z : Fin (r + 1) → X => (Quotient.mk'' z : D.Cosets U))
            ((D.semidirectAction g).apply_symm_apply x) }
  map_one' := by
    apply Equiv.ext
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change Quotient.mk'' (D.semidirectAction 1 x) = Quotient.mk'' x
      rw [map_one]
      rfl
  map_mul' g h := by
    apply Equiv.ext
    intro q
    induction q using Quotient.inductionOn with
    | h x =>
      change Quotient.mk'' (D.semidirectAction (g * h) x) =
        Quotient.mk'' (D.semidirectAction g (D.semidirectAction h x))
      rw [map_mul]
      rfl

@[simp] theorem cosetAction_mk (g : D.Semidirect) (x : Fin (r + 1) → X) :
    D.cosetAction U hU g (Quotient.mk'' x) = Quotient.mk'' (D.semidirectAction g x) := rfl

include hU in
theorem cosetAction_preserves (g : D.Semidirect) (q : D.Cosets U)
    (hq : D.cosetCondition U q) : D.cosetCondition U (D.cosetAction U hU g q) := by
  induction q using Quotient.inductionOn with
  | h x => exact D.semidirectAction_pointCondition U hU g x hq

/-- The action on precisely the Lang-condition cosets, not on supplied abstract points. -/
def pointCosetAction : D.Semidirect →* Equiv.Perm (D.PointCosets U) where
  toFun g :=
    { toFun q := ⟨D.cosetAction U hU g q.val, D.cosetAction_preserves U hU g q.val q.property⟩
      invFun q := ⟨D.cosetAction U hU g⁻¹ q.val, D.cosetAction_preserves U hU g⁻¹ q.val q.property⟩
      left_inv q := by
        apply Subtype.ext
        change D.cosetAction U hU g⁻¹ (D.cosetAction U hU g q.val) = q.val
        rw [map_inv]
        exact (D.cosetAction U hU g).symm_apply_apply q.val
      right_inv q := by
        apply Subtype.ext
        change D.cosetAction U hU g (D.cosetAction U hU g⁻¹ q.val) = q.val
        rw [map_inv]
        exact (D.cosetAction U hU g).apply_symm_apply q.val }
  map_one' := by
    apply Equiv.ext
    intro q
    apply Subtype.ext
    exact congrArg (fun f : Equiv.Perm (D.Cosets U) => f q.val) (D.cosetAction U hU).map_one
  map_mul' g h := by
    apply Equiv.ext
    intro q
    apply Subtype.ext
    exact congrArg (fun f : Equiv.Perm (D.Cosets U) => f q.val) ((D.cosetAction U hU).map_mul g h)

@[simp] theorem pointCosetAction_mk (g : D.Semidirect) (x : Fin (r + 1) → X)
    (hx : D.pointCondition U x) :
    D.pointCosetAction U hU g (D.pointCosetMk U x hx) =
      D.pointCosetMk U (D.semidirectAction g x) (D.semidirectAction_pointCondition U hU g x hx) := rfl

end Feit.SkewFixedPointAction.Data
