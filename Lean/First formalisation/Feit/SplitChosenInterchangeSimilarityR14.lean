import Feit.TwoHeckeComponentSupportR14
import Feit.CoefficientMatrixSimilarityR14

/-! Literal coefficient similarity fixes the actual interchange using the
two original quotient generator families. No compatibility of the chosen
companion isomorphism with those generators is assumed. -/
noncomputable section
open TensorProduct
namespace Feit.SplitChosenInterchangeSimilarityR14
open CoxeterHeckePresentationR2 TypeA4LongestWordR13

variable {A B I J L : Type*} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field L] [CharZero L]

theorem interchange_fixed (m : A ≃ₐ[ℚ] Matrix I I ℚ) (e : A ≃ₐ[ℚ] B)
    (qA qB : ℚ) (rhoA : TypeA ℚ 5 qA →ₐ[ℚ] A) (hA : Function.Surjective rhoA)
    (rhoB : TypeA ℚ 5 qB →ₐ[ℚ] B) (hB : Function.Surjective rhoB)
    (f : A ⊗[ℚ] B →ₐ[ℚ] Matrix J J L)
    (sigma : L ≃+* L) (U : (Matrix J J L)ˣ)
    (hleft : ∀ i,
      U.val * (f (rhoA (simple qA i) ⊗ₜ[ℚ] (1 : B))).map sigma * U.inv =
        f (rhoA (simple qA i) ⊗ₜ[ℚ] (1 : B)))
    (hright : ∀ i,
      U.val * (f ((1 : A) ⊗ₜ[ℚ] rhoB (simple qB i))).map sigma * U.inv =
        f ((1 : A) ⊗ₜ[ℚ] rhoB (simple qB i))) :
    U.val * (f (SplitChosenInterchangeR14.interchangeUnit m e).val).map sigma * U.inv =
      f (SplitChosenInterchangeR14.interchangeUnit m e).val := by
  have hl : ∀ i, CoefficientMatrixSimilarityR14.similarity sigma U
      (f (rhoA (simple qA i) ⊗ₜ[ℚ] (1 : B))) =
        f (rhoA (simple qA i) ⊗ₜ[ℚ] (1 : B)) := by
    intro i
    rw [CoefficientMatrixSimilarityR14.similarity_apply]
    exact hleft i
  have hr : ∀ i, CoefficientMatrixSimilarityR14.similarity sigma U
      (f ((1 : A) ⊗ₜ[ℚ] rhoB (simple qB i))) =
        f ((1 : A) ⊗ₜ[ℚ] rhoB (simple qB i)) := by
    intro i
    rw [CoefficientMatrixSimilarityR14.similarity_apply]
    exact hright i
  have h := TwoHeckeComponentSupportR14.interchange_fixed m e qA qB rhoA hA rhoB hB
    f (CoefficientMatrixSimilarityR14.similarity sigma U) hl hr
  simpa only [CoefficientMatrixSimilarityR14.similarity_apply] using h

end Feit.SplitChosenInterchangeSimilarityR14
