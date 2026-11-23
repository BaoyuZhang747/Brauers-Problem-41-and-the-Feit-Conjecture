import Feit.TwoAlphabetChosenExtractionR6
import Feit.MixedStaircasePositiveAdamsProductR6

/-! The actual chosen-omega coefficient expansion for a mixed family of
staircase labels. Remaining signed Newton atoms are retained, while chosen
scalars carry no spurious raw signed-letter factor. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.MixedTwoAlphabetChosenExtractionR6
open MvPolynomial TwoAlphabetNewtonTensorR6 TwoAlphabetChosenExtractionR6
open StaircaseYoungDiagramsR2 MixedStaircasePositiveAdamsProductR6

variable (R : Type*) [CommRing R] [Algebra ℚ R] (n D : ℕ)
  {O : Type*} [Fintype O] (w : O → ℕ) (hw : ∀ o, 0<w o)
  (c : O → R) (a : O → ℕ)

include hw in
theorem staircase_coefficient_allocation (k : ℕ)
    (hD : ∀ o, w o*(staircase (a o)).card≤D) :
    (postOmegaLetter R n D (formalProduct R D w c (fun o => staircase (a o)))).coeff k =
      ∑ s ∈ (Finset.univ.filter fun s : ∀ o, Finset (Fin (a o)) =>
        allocationDegree w a s=k),
        positiveAllocationWeight
          (fun o j => (-1 : R)^(w o*j-1) • psum (Fin n) R (w o*j))
          (fun o => MvPolynomial.C (c o)) a s := by
  rw [postOmegaLetter_formalProduct R n D w hw c (fun o => staircase (a o)) hD]
  exact full_product_coeff w _ _ a k

end Feit.MixedTwoAlphabetChosenExtractionR6
