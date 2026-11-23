import Feit.OuterActions
import Mathlib.Data.Fin.Basic

/-!
# The actual fixed-point group in the skew-coordinate construction

Round08 `red:skew-fixed-points`, in the proof of `red:skew-levi`.
For r+1 coordinates, the endomorphism below is exactly the coordinate formula
for S inverse followed by diagonal psi, where S rotates left and applies
sigma at the last coordinate. From psi^(r+1)=sigma followed by F we construct
the group isomorphism Fix(F) to Fix(skewF), with literal coordinates psi^j(x).

This proves the group-level fixed-point assertion. It does not construct
algebraic varieties, prove the Steinberg property, or supply the cohomological
and character-theoretic conclusions of the source lemma.
-/

noncomputable section
namespace Feit.SkewFixedPoints

variable {X : Type*} [Group X]

/-- The actual fixed-point subgroup of an endomorphism. -/
def fixedSubgroup (F : X →* X) : Subgroup X := F.eqLocus (MonoidHom.id X)

/-- The actual skew endomorphism on r+1 coordinates. -/
def skewF (r : ℕ) (σ : MulAut X) (ψ : X →* X) :
    (Fin (r + 1) → X) →* (Fin (r + 1) → X) where
  toFun x := Fin.cases (σ.symm (ψ (x (Fin.last r)))) (fun i => ψ (x i.castSucc))
  map_one' := by ext i; cases i using Fin.cases <;> simp
  map_mul' x y := by ext i; cases i using Fin.cases <;> simp

@[simp] theorem skewF_zero (r : ℕ) (σ : MulAut X) (ψ : X →* X)
    (x : Fin (r + 1) → X) :
    skewF r σ ψ x 0 = σ.symm (ψ (x (Fin.last r))) := rfl

@[simp] theorem skewF_succ (r : ℕ) (σ : MulAut X) (ψ : X →* X)
    (x : Fin (r + 1) → X) (i : Fin r) :
    skewF r σ ψ x i.succ = ψ (x i.castSucc) := rfl

/-- The source's literal tuple, before restricting to fixed points. -/
def orbitTuple (r : ℕ) (ψ : X →* X) : X →* (Fin (r + 1) → X) where
  toFun x i := ψ^[i.val] x
  map_one' := by ext i; exact iterate_map_one ψ i.val
  map_mul' x y := by ext i; exact iterate_map_mul ψ i.val x y

@[simp] theorem orbitTuple_apply (r : ℕ) (ψ : X →* X) (x : X)
    (i : Fin (r + 1)) : orbitTuple r ψ x i = ψ^[i.val] x := rfl

/-- Every fixed tuple is determined by its first coordinate. -/
theorem fixed_coordinates (r : ℕ) (σ : MulAut X) (ψ : X →* X)
    (x : fixedSubgroup (skewF r σ ψ)) (i : Fin (r + 1)) :
    x.val i = ψ^[i.val] (x.val 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have h := congrFun x.property i.succ
    change ψ (x.val i.castSucc) = x.val i.succ at h
    rw [← h, ih]
    exact (Function.iterate_succ_apply' ψ i.val (x.val 0)).symm

variable (r : ℕ) (σ : MulAut X) (ψ F : X →* X)
variable (hpower : ∀ x : X, ψ^[r + 1] x = σ (F x))

include hpower in
/-- The wraparound equation implies the first coordinate is F-fixed. -/
theorem first_mem_fixed (x : fixedSubgroup (skewF r σ ψ)) :
    x.val 0 ∈ fixedSubgroup F := by
  change F (x.val 0) = x.val 0
  apply σ.injective
  rw [← hpower, Function.iterate_succ_apply' ψ r (x.val 0)]
  have hlast := fixed_coordinates r σ ψ x (Fin.last r)
  change x.val (Fin.last r) = ψ^[r] (x.val 0) at hlast
  rw [← hlast]
  have h := congrFun x.property 0
  change σ.symm (ψ (x.val (Fin.last r))) = x.val 0 at h
  simpa only [MulEquiv.apply_symm_apply] using congrArg σ h

include hpower in
theorem orbitTuple_mem_fixed (x : fixedSubgroup F) :
    orbitTuple r ψ x.val ∈ fixedSubgroup (skewF r σ ψ) := by
  change skewF r σ ψ (orbitTuple r ψ x.val) = orbitTuple r ψ x.val
  ext i
  cases i using Fin.cases with
  | zero =>
    change σ.symm (ψ (ψ^[r] x.val)) = x.val
    rw [← Function.iterate_succ_apply' ψ r x.val, hpower]
    have hx : F x.val = x.val := x.property
    rw [hx, σ.symm_apply_apply]
  | succ i =>
    change ψ (ψ^[i.val] x.val) = ψ^[i.val + 1] x.val
    exact (Function.iterate_succ_apply' ψ i.val x.val).symm

/-- The actual group isomorphism in `red:skew-fixed-points`. -/
def fixedPointEquiv : fixedSubgroup F ≃* fixedSubgroup (skewF r σ ψ) where
  toFun x := ⟨orbitTuple r ψ x.val, orbitTuple_mem_fixed r σ ψ F hpower x⟩
  invFun x := ⟨x.val 0, first_mem_fixed r σ ψ F hpower x⟩
  left_inv _ := rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    exact (fixed_coordinates r σ ψ x i).symm
  map_mul' x y := Subtype.ext (map_mul (orbitTuple r ψ) x.val y.val)

@[simp] theorem fixedPointEquiv_apply (x : fixedSubgroup F) (i : Fin (r + 1)) :
    (fixedPointEquiv r σ ψ F hpower x).val i = ψ^[i.val] x.val := rfl

@[simp] theorem fixedPointEquiv_symm_apply (x : fixedSubgroup (skewF r σ ψ)) :
    ((fixedPointEquiv r σ ψ F hpower).symm x).val = x.val 0 := rfl

end Feit.SkewFixedPoints
