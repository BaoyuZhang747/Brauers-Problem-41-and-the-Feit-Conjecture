import Feit.ConjugateWeightMatrixAlgebraR7

/-! The actual inverse-coefficient Lang equation makes a conjugated equality-
weight matrix algebra stable under coefficient transpose, including singular
matrices. The proof uses literal matrix multiplication and the original
permutation of weight fibers; no algebraic-group or descent premise. -/

noncomputable section
namespace Feit.ConjugateWeightAdjointR7
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open WeightedZeroGradeBlocksR3 ConjugateWeightMatrixAlgebraR7

variable (K I : Type*) [Field K] [Fintype I] [DecidableEq I]
  (w : I→ℤ) (h : GeneralLinearGroup I K) (sigma : K≃+*K)

def adjoint (X : Matrix I I K) : Matrix I I K := (X.map sigma).transpose

theorem adjoint_zeroGrade (X : Matrix I I K) (hX : X∈zeroGrade w K) :
    adjoint K I sigma X∈zeroGrade w K := by
  intro i j hij
  change sigma (X j i)=0
  rw [hX j i (fun hj => hij (sub_eq_zero.mpr (sub_eq_zero.mp hj).symm)),map_zero]

theorem adjoint_inner (e : Equiv.Perm I)
    (hh : inverseTranspose (coefficients sigma h)=h*permutationUnit K e)
    (X : Matrix I I K) :
    adjoint K I sigma (inner K I h X)=
      inner K I h (Matrix.reindex e e (adjoint K I sigma X)) := by
  have hv := congrArg Units.val hh
  have hi := congrArg (fun g : GeneralLinearGroup I K => g.inv) hh
  change (h.inv.map sigma).transpose=h.val*(permutationUnit K e).val at hv
  change (h.val.map sigma).transpose=(permutationUnit K e).inv*h.inv at hi
  rw [adjoint,inner_apply,Matrix.map_mul,Matrix.map_mul,Matrix.transpose_mul,
    Matrix.transpose_mul,hv,hi,inner_apply,reindex_eq_conjugation]
  simp only [adjoint,mul_assoc]
  rfl

theorem adjoint_mem (e : Equiv.Perm I)
    (he : ∀i j,w (e i)=w (e j) ↔ w i=w j)
    (hh : inverseTranspose (coefficients sigma h)=h*permutationUnit K e)
    (X : Matrix I I K) (hX : X∈conjugateAlgebra K I w h) :
    adjoint K I sigma X∈conjugateAlgebra K I w h := by
  obtain ⟨Y,hY,rfl⟩ := hX
  change adjoint K I sigma (inner K I h Y)∈conjugateAlgebra K I w h
  rw [adjoint_inner K I h sigma e hh]
  exact ⟨_,reindex_zeroGrade K I w e he _ (adjoint_zeroGrade K I w sigma Y hY),rfl⟩

theorem adjoint_twice (hsigma : Function.Involutive sigma) (X : Matrix I I K) :
    adjoint K I sigma (adjoint K I sigma X)=X := by
  ext i j
  exact hsigma (X i j)

end Feit.ConjugateWeightAdjointR7
