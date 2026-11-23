import Feit.ChosenPowerProductOmegaR6
import Feit.HallLittlewoodOneRowCoordinateR6

/-! Actual chosen one-row theta coordinates are extracted only after omega.
For each signed power-product tensor factor the resulting coordinate is one.
The row condition is literal exponent data, to be discharged by the actual
chosen scalar fiber; no character or coefficient value is a premise. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.ChosenOneRowFunctionalR6
open FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open CenteredThetaFunctionalComparisonR6 FiniteSchurTransposeR6
open ChosenPowerProductOmegaR6 FiniteOneLetterExtractionR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  {n d : ℕ}

include ht hmon in
theorem transposeCoefficient_eq_oneLetter (q : ℤ) (hn : 0 < n) (hdn : d ≤ n)
    (p : space ℂ n d) (mu : PartitionOf d)
    (hmu : SchurMonomialTriangularityInputR6.rowExponent ((allEquiv n d hdn).symm mu) =
      Finsupp.single (⟨0,hn⟩ : Fin n) d) :
    transposeCoefficient h hb ht q n d hdn mu p =
      (oneLetter ℂ (⟨0,hn⟩ : Fin n)
        (schurTranspose h hb ht ℂ n d hdn p).val).coeff d := by
  rw [HallLittlewoodOneRowCoordinateR6.transposeCoefficient_one_row h hb ht hmon
    q hn hdn p mu hmu, oneLetter_coeff]

variable (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  {O : Type*} [Fintype O] (w : O → ℕ) (hw : ∀ o, 0 < w o)

include homega hmon hw in
theorem signedPowerProduct_coordinate (q : ℤ) (hn : 0 < n) (hdn : (∑ o, w o) ≤ n)
    (mu : PartitionOf (∑ o, w o))
    (hmu : SchurMonomialTriangularityInputR6.rowExponent ((allEquiv n (∑ o, w o) hdn).symm mu) =
      Finsupp.single (⟨0,hn⟩ : Fin n) (∑ o, w o)) :
    transposeCoefficient h hb ht q n (∑ o, w o) hdn mu (signedPowerProduct ℂ n w) = 1 := by
  rw [transposeCoefficient_eq_oneLetter h hb ht hmon q hn hdn _ mu hmu,
    oneLetter_omega_signedPowerProduct_coeff ℂ n w h hb ht homega hw hdn]
  simp

end Feit.ChosenOneRowFunctionalR6
