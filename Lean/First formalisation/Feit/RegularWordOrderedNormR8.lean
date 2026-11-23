import Feit.CorrectedAutomorphismNormR6
import Mathlib.GroupTheory.SemidirectProduct

/-! The literal left coordinate of a semidirect word power is its ordered
norm, with a coefficient-embedding transport retaining every matrix defect. -/
noncomputable section
namespace Feit.RegularWordOrderedNormR8
open CorrectedAutomorphismNormR6
variable {G Q H : Type*} [Group G] [Group Q] [Group H]

theorem left_power (A : Q→*MulAut G) (x : SemidirectProduct G Q A) (r : ℕ) :
    (x^r).left=orderedNorm (A x.right) x.left r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ']
    change x.left*A x.right (x^r).left=orderedNorm (A x.right) x.left (r+1)
    rw [ih,orderedNorm_succ]

theorem map_norm (j : G→*H) (f : MulAut G) (g : MulAut H)
    (hj : ∀x,j (f x)=g (j x)) (y : G) (r : ℕ) :
    j (orderedNorm f y r)=orderedNorm g (j y) r := by
  induction r with
  | zero => exact map_one j
  | succ r ih => rw [orderedNorm_succ,map_mul,hj,ih,orderedNorm_succ]

theorem embedded_left_power (A : Q→*MulAut G) (x : SemidirectProduct G Q A)
    (j : G→*H) (f : MulAut H) (hj : ∀g,j (A x.right g)=f (j g)) (r : ℕ) :
    j (x^r).left=orderedNorm f (j x.left) r := by
  rw [left_power]
  exact map_norm j (A x.right) f hj x.left r
end Feit.RegularWordOrderedNormR8
