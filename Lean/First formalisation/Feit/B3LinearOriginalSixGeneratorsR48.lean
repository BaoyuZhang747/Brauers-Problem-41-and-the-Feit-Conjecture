import Feit.B3LinearOriginalWholeGeneratorsR48

/-! Reindex the actual three signed-pair generator identity by the six
literal labels used in the original range-coverage theorem. -/
noncomputable section
set_option Elab.async false
namespace Feit.B3LinearOriginalSixGeneratorsR48
open Representation B3LinearSignProjectorsR46 B3LinearOriginalWholeGeneratorsR48
open scoped BigOperators

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
  (rho : Representation ℂ G V)
  (p : Fin 3 → IntertwiningMap rho rho) (hp : ∀ k, IsIdempotentElem (p k))
  (A n : Fin 3 → Type*) [∀ k, Ring (A k)] [∀ k, Algebra ℂ (A k)]
  [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
  (alpha : ∀ k, A k →ₐ[ℂ] IntertwiningMap (p k).range.toRepresentation (p k).range.toRepresentation)
  (eta : ∀ k, Matrix (n k) (n k) ℂ →ₐ[ℂ] A k)
  (i : ∀ k, n k) (c : ∀ k, A k) (hshape : ∑ k : Fin 3, p k=1)

include hshape in
theorem original_six_generators :
    (∑ l : Fin 3 × Bool, ∑ j : n l.1,
      liftAdd rho (p l.1) (hp l.1) (alpha l.1) (eta l.1 (Matrix.single j (i l.1) 1)) *
      liftAdd rho (p l.1) (hp l.1) (alpha l.1)
        (originalProjector (eta l.1) (i l.1) (if l.2 then c l.1 else -c l.1)) *
      liftAdd rho (p l.1) (hp l.1) (alpha l.1) (eta l.1 (Matrix.single (i l.1) j 1)))=1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  simpa only [Finset.sum_add_distrib, Bool.false_eq_true, ↓reduceIte] using
    original_three_shape_generators rho p hp A n alpha eta i c hshape

end Feit.B3LinearOriginalSixGeneratorsR48
