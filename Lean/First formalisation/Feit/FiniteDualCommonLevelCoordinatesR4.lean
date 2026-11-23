import Feit.FiniteDualCommonLevelExpressionsR4
import Feit.FiniteDualGreenCoordinatesR3

/-! The literal Fourier--Schur expression computed at a positive multiple
of n! belongs to the original symmetric coefficient space. Its coordinates
in the fixed normalized Hall--Littlewood basis are exactly the original
coordinates after the proved genuine norm-label equivalence. No arbitrary
coordinate family or equality of stable families is an input. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteDualCommonLevelCoordinatesR4
open FiniteTorusDualLabelsR3 FiniteTorusCommonLevelLabelsR3
open FiniteDualCommonLevelExpressionsR4 FiniteDualSchurPolynomialsR3
open FiniteDualGreenCoordinatesR3 FiniteScalarFrobeniusOrbitsR3
open MultialphabetSymmetricCoordinatesR3 FinitePrimaryBasisIndicesR3

variable (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n M : ℕ) (hM : 0 < M)
  (hdiv : commonLevel n ∣ M)

local instance : DecidableEq (LinearOrbits F L n) := Classical.decEq _
local instance : DecidableEq (UnitaryOrbits F L n) := Classical.decEq _

theorem linearExpressionAt_eq_backward (lam : LinearLabelsAt F L n M hM) :
    linearExpressionAt F L n M hM lam =
      linearExpression F L n ((linearLabelsEquiv F L n M hM hdiv).symm lam) := by
  simpa only [Equiv.apply_symm_apply] using
    linearExpressionAt_labelsEquiv F L n M hM hdiv
      ((linearLabelsEquiv F L n M hM hdiv).symm lam)

theorem unitaryExpressionAt_eq_backward (lam : UnitaryLabelsAt F L n M hM) :
    unitaryExpressionAt F L n M hM lam =
      unitaryExpression F L n ((unitaryLabelsEquiv F L n M hM hdiv).symm lam) := by
  simpa only [Equiv.apply_symm_apply] using
    unitaryExpressionAt_labelsEquiv F L n M hM hdiv
      ((unitaryLabelsEquiv F L n M hM hdiv).symm lam)

def linearVectorAt (lam : LinearLabelsAt F L n M hM) :
    space ℂ (linearDegree F L (n := n)) n n := by
  refine ⟨linearExpressionAt F L n M hM lam, ?_, ?_⟩
  · rw [linearExpressionAt_eq_backward F L n M hM hdiv]
    exact linearExpression_weighted F L n _
  · intro s
    rw [linearExpressionAt_eq_backward F L n M hM hdiv]
    exact rename_linearExpression F L n s _

def unitaryVectorAt (lam : UnitaryLabelsAt F L n M hM) :
    space ℂ (unitaryDegree F L (n := n)) n n := by
  refine ⟨unitaryExpressionAt F L n M hM lam, ?_, ?_⟩
  · rw [unitaryExpressionAt_eq_backward F L n M hM hdiv]
    exact unitaryExpression_weighted F L n _
  · intro s
    rw [unitaryExpressionAt_eq_backward F L n M hM hdiv]
    exact rename_unitaryExpression F L n s _

theorem linearVectorAt_val (lam : LinearLabelsAt F L n M hM) :
    (linearVectorAt F L n M hM hdiv lam).val = linearExpressionAt F L n M hM lam := rfl

theorem unitaryVectorAt_val (lam : UnitaryLabelsAt F L n M hM) :
    (unitaryVectorAt F L n M hM hdiv lam).val = unitaryExpressionAt F L n M hM lam := rfl

theorem linearVectorAt_labelsEquiv (lam : LinearLabels F L n) :
    linearVectorAt F L n M hM hdiv (linearLabelsEquiv F L n M hM hdiv lam) =
      linearVector F L n lam := by
  apply Subtype.ext
  exact linearExpressionAt_labelsEquiv F L n M hM hdiv lam

theorem unitaryVectorAt_labelsEquiv (lam : UnitaryLabels F L n) :
    unitaryVectorAt F L n M hM hdiv (unitaryLabelsEquiv F L n M hM hdiv lam) =
      unitaryVector F L n lam := by
  apply Subtype.ext
  exact unitaryExpressionAt_labelsEquiv F L n M hM hdiv lam

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)

def linearCoordinateAt (lam : LinearLabelsAt F L n M hM)
    (i : Index (linearDegree F L (n := n)) n) : ℂ :=
  (linearBasis h hb F L n).repr (linearVectorAt F L n M hM hdiv lam) i

def unitaryCoordinateAt (lam : UnitaryLabelsAt F L n M hM)
    (i : Index (unitaryDegree F L (n := n)) n) : ℂ :=
  (unitaryBasis h hb F L n).repr (unitaryVectorAt F L n M hM hdiv lam) i

theorem linearCoordinateAt_labelsEquiv (lam : LinearLabels F L n)
    (i : Index (linearDegree F L (n := n)) n) :
    linearCoordinateAt F L n M hM hdiv h hb (linearLabelsEquiv F L n M hM hdiv lam) i =
      linearCoordinate h hb F L n lam i := by
  unfold linearCoordinateAt linearCoordinate
  rw [linearVectorAt_labelsEquiv]

theorem unitaryCoordinateAt_labelsEquiv (lam : UnitaryLabels F L n)
    (i : Index (unitaryDegree F L (n := n)) n) :
    unitaryCoordinateAt F L n M hM hdiv h hb (unitaryLabelsEquiv F L n M hM hdiv lam) i =
      unitaryCoordinate h hb F L n lam i := by
  unfold unitaryCoordinateAt unitaryCoordinate
  rw [unitaryVectorAt_labelsEquiv]

theorem linear_expansionAt (lam : LinearLabelsAt F L n M hM) :
    ∑ i, linearCoordinateAt F L n M hM hdiv h hb lam i • linearBasis h hb F L n i =
      linearVectorAt F L n M hM hdiv lam := by
  classical
  exact (linearBasis h hb F L n).sum_repr _

theorem unitary_expansionAt (lam : UnitaryLabelsAt F L n M hM) :
    ∑ i, unitaryCoordinateAt F L n M hM hdiv h hb lam i • unitaryBasis h hb F L n i =
      unitaryVectorAt F L n M hM hdiv lam := by
  classical
  exact (unitaryBasis h hb F L n).sum_repr _

end Feit.FiniteDualCommonLevelCoordinatesR4
