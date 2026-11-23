import Feit.SkewFixedPoints

/-!
# Literal skew rotation on the full product of groups

The source's S acts on every tuple, not only on fixed points. Its positive
power is proved to be the diagonal sigma action. This is the group-level
rotation calculation preceding `red:skew-relations`.
-/

noncomputable section
namespace Feit.SkewLeviActionRotation

variable {X : Type*} [Group X] (r : ℕ) (σ : MulAut X)

def rotation : MulAut (Fin (r + 1) → X) where
  toFun x := Fin.lastCases (σ (x 0)) (fun i => x i.succ)
  invFun x := Fin.cases (σ.symm (x (Fin.last r))) (fun i => x i.castSucc)
  left_inv x := by
    funext i
    cases i using Fin.cases <;> simp
  right_inv x := by
    funext i
    cases i using Fin.lastCases <;> simp
  map_mul' x y := by
    funext i
    cases i using Fin.lastCases <;> simp

@[simp] theorem rotation_castSucc (x : Fin (r + 1) → X) (i : Fin r) :
    rotation r σ x i.castSucc = x i.succ := by simp [rotation]

@[simp] theorem rotation_last (x : Fin (r + 1) → X) :
    rotation r σ x (Fin.last r) = σ (x 0) := by simp [rotation]

@[simp] theorem rotation_symm_zero (x : Fin (r + 1) → X) :
    (rotation r σ).symm x 0 = σ.symm (x (Fin.last r)) := rfl

@[simp] theorem rotation_symm_succ (x : Fin (r + 1) → X) (i : Fin r) :
    (rotation r σ).symm x i.succ = x i.castSucc := rfl

/-- Before wraparound, iterating the rotation reads the indexed coordinate. -/
theorem rotation_pow_zero (i : Fin (r + 1)) (x : Fin (r + 1) → X) :
    (rotation r σ ^ i.val) x 0 = x i := by
  induction i using Fin.induction generalizing x with
  | zero => rfl
  | succ i ih =>
    change (rotation r σ ^ (i.val + 1)) x 0 = x i.succ
    rw [pow_succ]
    change (rotation r σ ^ i.val) (rotation r σ x) 0 = x i.succ
    exact (ih (rotation r σ x)).trans (rotation_castSucc r σ x i)

theorem rotation_power_zero (x : Fin (r + 1) → X) :
    (rotation r σ ^ (r + 1)) x 0 = σ (x 0) := by
  rw [pow_succ]
  change (rotation r σ ^ r) (rotation r σ x) 0 = σ (x 0)
  exact (rotation_pow_zero r σ (Fin.last r) (rotation r σ x)).trans (rotation_last r σ x)

/-- The full product power identity, retaining a possibly nontrivial sigma. -/
theorem rotation_power (x : Fin (r + 1) → X) (i : Fin (r + 1)) :
    (rotation r σ ^ (r + 1)) x i = σ (x i) := by
  calc
    (rotation r σ ^ (r + 1)) x i =
        (rotation r σ ^ i.val) ((rotation r σ ^ (r + 1)) x) 0 :=
      (rotation_pow_zero r σ i _).symm
    _ = (rotation r σ ^ (r + 1)) ((rotation r σ ^ i.val) x) 0 := by
      change ((rotation r σ ^ i.val) * (rotation r σ ^ (r + 1))) x 0 =
        ((rotation r σ ^ (r + 1)) * (rotation r σ ^ i.val)) x 0
      rw [← pow_add, ← pow_add]
      exact congrArg (fun n : ℕ => (rotation r σ ^ n) x 0) (Nat.add_comm i.val (r + 1))
    _ = σ ((rotation r σ ^ i.val) x 0) := rotation_power_zero r σ _
    _ = σ (x i) := congrArg σ (rotation_pow_zero r σ i x)

/-- The source's skew F is literally inverse rotation after diagonal psi. -/
theorem skewF_eq (ψ : X →* X) (x : Fin (r + 1) → X) :
    SkewFixedPoints.skewF r σ ψ x = (rotation r σ).symm (fun i => ψ (x i)) := rfl

end Feit.SkewLeviActionRotation
