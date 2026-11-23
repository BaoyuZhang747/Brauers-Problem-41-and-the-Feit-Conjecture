import Feit.FiniteSchurOmegaFieldR6
import Feit.FiniteSchurTransposeDegreeCastR6

/-! The actual signed Newton product has transpose-HL coefficient one at
its literal weighted row-sum shape. Omega cancels its Fourier signs; the
coefficient is then the proved leading coordinate of the actual Schur
Adams product. The shape comparison is an explicit diagram equality,
not a coefficient, character, functional or multiplicity assumption. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.FiniteSignedProductTopCoefficientR6
open FiniteHomogeneousSymmetricR3 PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open FiniteSchurOmegaFieldR6 FiniteSchurAdamsCoordinatesR6 FiniteSchurMonomialSupportR6
open CenteredThetaFunctionalComparisonR6 FiniteSignedProductVectorR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hm : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  {O : Type*} [Fintype O] [DecidableEq O]
  (n : ℕ) (w : O → ℕ) (hw : ∀ o, 0 < w o)
  (mu : O → YoungDiagram) (hmu : ∀ o, (mu o).card ≤ n)
  (d : ℕ) (hd : (∑ o, w o*(mu o).card) = d) (hdn : d ≤ n)
  (target : PartitionOf d)
  (htarget : diagram (weightedShape w (fun o => (mu o).card)
    (originalShape n mu hmu)) = target.val)

include homega hdual hm hw htarget in
theorem transposeCoefficient_castVector (q : ℤ) :
    transposeCoefficient h hb ht q n d hdn target (castVector ℂ n w mu hmu d hd) = 1 := by
  change SpecializedHallLittlewoodBasisR3.coefficients h hb (integralEvaluation q)
    (FiniteSchurTransposeR6.schurTranspose h hb ht ℂ n d hdn
      (castVector ℂ n w mu hmu d hd)) ((allEquiv n d hdn).symm target) = 1
  rw [omega_castVector h hb ht homega ℂ n w hw mu hdual hmu d hd hdn,
    FiniteSchurTransposeDegreeCastR6.coefficients_cast_of_diagram h hb n hd
      (integralEvaluation q) hdn
      (productVector ℂ w (fun o => (mu o).card) (originalShape n mu hmu))
      (weightedShape w (fun o => (mu o).card) (originalShape n mu hmu)) target htarget]
  exact coefficient_top ℂ w (fun o => (mu o).card) (originalShape n mu hmu)
    h hb ht hm (integralEvaluation q) (fun o => (hw o).ne')

end Feit.FiniteSignedProductTopCoefficientR6
