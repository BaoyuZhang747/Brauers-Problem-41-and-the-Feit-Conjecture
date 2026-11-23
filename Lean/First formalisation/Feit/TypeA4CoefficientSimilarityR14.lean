import Feit.TypeA4SplitTensorCorrectionR14
import Feit.CoefficientMatrixSimilarityR14

/-! Literal coefficient similarities U * sigma(X) * U.inverse fix the SAME
constructed opposition and correction units when they fix the original
embedded Hecke generators. No fixedness of either unit is a premise. -/
noncomputable section
open TensorProduct
namespace Feit.TypeA4CoefficientSimilarityR14
open CoxeterHeckePresentationR2 HeckeCoxeterBasisInputR2 HeckeAbsoluteSimpleInputR2
open TypeA4LongestWordR13 TypeA4SplitTensorCorrectionR14 CoefficientMatrixSimilarityR14

variable {A I : Type} [Ring A] [Algebra ℚ A]
  [Fintype I] [DecidableEq I] [Nonempty I]
variable (hBasis : TypeABasisInput.{0}) (hAbsolute : TypeAAbsoluteSimpleInput.{0,0})
  (r : ℚ) (hr : r ≠ 0) (rho : TypeA ℚ 5 (r ^ 2) →ₐ[ℚ] A)
  (hrho : Function.Surjective rho) (e : A ≃ₐ[ℚ] Matrix I I ℚ)
variable {L J : Type*} [Field L] [CharZero L] [Fintype J] [DecidableEq J]

theorem unit_fixed (embed : A →ₐ[ℚ] Matrix J J L)
    (sigma : L ≃+* L) (U : (Matrix J J L)ˣ)
    (h : ∀ i, U.val * (embed (rho (simple (r ^ 2) i))).map sigma * U.inv =
      embed (rho (simple (r ^ 2) i))) :
    U.val * (embed (unit hBasis hAbsolute r hr rho hrho e).val).map sigma * U.inv =
      embed (unit hBasis hAbsolute r hr rho hrho e).val := by
  have hg : ∀ i, similarity sigma U (embed (rho (simple (r ^ 2) i))) =
      embed (rho (simple (r ^ 2) i)) := by
    simpa only [similarity_apply] using h
  simpa only [similarity_apply] using unit_coefficient_fixed
    hBasis hAbsolute r hr rho hrho e embed (similarity sigma U) hg

theorem correctionUnit_fixed (embed : A ⊗[ℚ] A →ₐ[ℚ] Matrix J J L)
    (sigma : L ≃+* L) (U : (Matrix J J L)ˣ)
    (hleft : ∀ i,
      U.val * (embed (rho (simple (r ^ 2) i) ⊗ₜ[ℚ] (1 : A))).map sigma * U.inv =
        embed (rho (simple (r ^ 2) i) ⊗ₜ[ℚ] (1 : A)))
    (hright : ∀ i,
      U.val * (embed ((1 : A) ⊗ₜ[ℚ] rho (simple (r ^ 2) i))).map sigma * U.inv =
        embed ((1 : A) ⊗ₜ[ℚ] rho (simple (r ^ 2) i))) :
    U.val * (embed (correctionUnit hBasis hAbsolute r hr rho hrho e).val).map sigma * U.inv =
      embed (correctionUnit hBasis hAbsolute r hr rho hrho e).val := by
  have hl : ∀ i, similarity sigma U (embed (rho (simple (r ^ 2) i) ⊗ₜ[ℚ] (1 : A))) =
      embed (rho (simple (r ^ 2) i) ⊗ₜ[ℚ] (1 : A)) := by
    simpa only [similarity_apply] using hleft
  have hr' : ∀ i, similarity sigma U (embed ((1 : A) ⊗ₜ[ℚ] rho (simple (r ^ 2) i))) =
      embed ((1 : A) ⊗ₜ[ℚ] rho (simple (r ^ 2) i)) := by
    simpa only [similarity_apply] using hright
  simpa only [similarity_apply] using correctionUnit_coefficient_fixed
    hBasis hAbsolute r hr rho hrho e embed (similarity sigma U) hl hr'

end Feit.TypeA4CoefficientSimilarityR14
