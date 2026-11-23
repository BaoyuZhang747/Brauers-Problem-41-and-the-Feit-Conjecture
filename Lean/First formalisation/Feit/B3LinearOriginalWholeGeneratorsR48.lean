import Feit.B3LinearOriginalSignGeneratorsR48
import Feit.B3LinearOriginalGlobalSignRangesR48

/-! The actual three original shape corners: extend their literal matrix
units and signed projectors to the whole induced representation. The local
two-sign generator identity and the original sum of shape idempotents then
generate the whole identity. No global matrix-product decomposition or six
constituent exhaustion is assumed. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalWholeGeneratorsR48
open Representation RepresentationLiteralRangeCornerR14 B3LinearSignProjectorsR46
open B3LinearOriginalGlobalSignRangesR48
open scoped BigOperators

section OneShape
variable {G V A n : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  [Ring A] [Algebra ℂ A] [Fintype n] [DecidableEq n]
  (rho : Representation ℂ G V) (p : IntertwiningMap rho rho) (hp : IsIdempotentElem p)
  (alpha : A →ₐ[ℂ] IntertwiningMap p.range.toRepresentation p.range.toRepresentation)

def liftAdd : A →+ IntertwiningMap rho rho where
  toFun x := globalProjector rho p hp (alpha x)
  map_zero' := by
    change ((cornerEquiv rho p hp) (alpha 0)).val=0
    rw [map_zero,map_zero]
    rfl
  map_add' x y := by
    change ((cornerEquiv rho p hp) (alpha (x+y))).val=_
    rw [map_add,map_add]
    rfl

theorem lift_mul (x y : A) :
    liftAdd rho p hp alpha (x*y)=liftAdd rho p hp alpha x*liftAdd rho p hp alpha y := by
  change ((cornerEquiv rho p hp) (alpha (x*y))).val=_
  rw [map_mul,map_mul]
  rfl

theorem lift_one : liftAdd rho p hp alpha 1=p := by
  change ((cornerEquiv rho p hp) (alpha 1)).val=p
  rw [map_one,map_one]
  rfl

theorem original_one_shape_generators (eta : Matrix n n ℂ →ₐ[ℂ] A) (i : n) (c : A) :
    (∑ j : n,
      (liftAdd rho p hp alpha (eta (Matrix.single j i 1)) *
        liftAdd rho p hp alpha (originalProjector eta i c) *
        liftAdd rho p hp alpha (eta (Matrix.single i j 1)) +
       liftAdd rho p hp alpha (eta (Matrix.single j i 1)) *
        liftAdd rho p hp alpha (originalProjector eta i (-c)) *
        liftAdd rho p hp alpha (eta (Matrix.single i j 1))))=p := by
  have h := congrArg (liftAdd rho p hp alpha)
    (B3LinearOriginalSignGeneratorsR48.original_two_sign_generators eta i c)
  simpa only [map_sum,map_add,lift_mul,lift_one] using h
end OneShape

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (rho : Representation ℂ G V)
  (p : Fin 3 → IntertwiningMap rho rho) (hp : ∀ k, IsIdempotentElem (p k))
  (A n : Fin 3 → Type*) [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)]
  [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  (alpha : ∀ k, A k →ₐ[ℂ] IntertwiningMap (p k).range.toRepresentation (p k).range.toRepresentation)
  (eta : ∀ k, Matrix (n k) (n k) ℂ →ₐ[ℂ] A k)
  (i : ∀ k, n k) (c : ∀ k, A k) (hshape : ∑ k : Fin 3, p k=1)

include hshape in
theorem original_three_shape_generators :
    (∑ k : Fin 3, ∑ j : n k,
      (liftAdd rho (p k) (hp k) (alpha k) (eta k (Matrix.single j (i k) 1)) *
        liftAdd rho (p k) (hp k) (alpha k) (originalProjector (eta k) (i k) (c k)) *
        liftAdd rho (p k) (hp k) (alpha k) (eta k (Matrix.single (i k) j 1)) +
       liftAdd rho (p k) (hp k) (alpha k) (eta k (Matrix.single j (i k) 1)) *
        liftAdd rho (p k) (hp k) (alpha k) (originalProjector (eta k) (i k) (-c k)) *
        liftAdd rho (p k) (hp k) (alpha k) (eta k (Matrix.single (i k) j 1))))=1 := by
  simp_rw [original_one_shape_generators]
  exact hshape

end Feit.B3LinearOriginalWholeGeneratorsR48
