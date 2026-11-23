import Feit.MultialphabetSupportProjectionR6
import Feit.FiniteDualGreenCoordinatesR3

/-! Support projection of the fixed full-Green Fourier--Schur numerator and
its fixed normalized Hall--Littlewood coordinates. Both signs use the same
literal algebra map and retain the exact original powers, labels and unitary
sign. No allocation expansion, character pairing or scalar value is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false

namespace Feit.FiniteDualGreenSupportProjectionR6
open FiniteTorusDualLabelsR3 FiniteScalarFrobeniusOrbitsR3
open FiniteDualSchurPolynomialsR3 FiniteDualGreenCoordinatesR3
open FinitePrimaryBasisIndicesR3 MultialphabetSupportProjectionR6
open FiniteDualOrbitPowersR3 FiniteNewtonDeterminantR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

theorem linearCoordinate_keep (A : Finset (LinearOrbits F L n))
    (lam : LinearLabels F L n) (i : Index (linearDegree F L (n := n)) n) :
    (linearBasis h hb F L n).repr
      (keepVector ℂ (linearDegree F L (n := n)) n n A (linearVector F L n lam)) i =
      if supportedPattern (linearDegree F L (n := n)) n A i.1 then
        linearCoordinate h hb F L n lam i else 0 := by
  exact normalized_coeff_keep ℂ (linearDegree F L (n := n)) n n h hb (algebraMap ℚ ℂ)
    (fun o => (linearDegree_bounds F L o).1) (Nat.card F)
    (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F) A (linearVector F L n lam) i

theorem unitaryCoordinate_keep (A : Finset (UnitaryOrbits F L n))
    (lam : UnitaryLabels F L n) (i : Index (unitaryDegree F L (n := n)) n) :
    (unitaryBasis h hb F L n).repr
      (keepVector ℂ (unitaryDegree F L (n := n)) n n A (unitaryVector F L n lam)) i =
      if supportedPattern (unitaryDegree F L (n := n)) n A i.1 then
        unitaryCoordinate h hb F L n lam i else 0 := by
  exact normalized_coeff_keep ℂ (unitaryDegree F L (n := n)) n n h hb (algebraMap ℚ ℂ)
    (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ))
    (neg_ne_zero.mpr (FiniteGreenMatrixValuesR3.fieldCard_ne_zero F)) A (unitaryVector F L n lam) i

theorem linearCoordinate_of_supported (A : Finset (LinearOrbits F L n))
    (lam : LinearLabels F L n) (i : Index (linearDegree F L (n := n)) n)
    (hi : supportedPattern (linearDegree F L (n := n)) n A i.1) :
    linearCoordinate h hb F L n lam i =
      (linearBasis h hb F L n).repr
        (keepVector ℂ (linearDegree F L (n := n)) n n A (linearVector F L n lam)) i := by
  rw [linearCoordinate_keep, if_pos hi]

theorem unitaryCoordinate_of_supported (A : Finset (UnitaryOrbits F L n))
    (lam : UnitaryLabels F L n) (i : Index (unitaryDegree F L (n := n)) n)
    (hi : supportedPattern (unitaryDegree F L (n := n)) n A i.1) :
    unitaryCoordinate h hb F L n lam i =
      (unitaryBasis h hb F L n).repr
        (keepVector ℂ (unitaryDegree F L (n := n)) n n A (unitaryVector F L n lam)) i := by
  rw [unitaryCoordinate_keep, if_pos hi]

omit h hb in
theorem projected_linearExpression (A : Finset (LinearOrbits F L n)) (lam : LinearLabels F L n) :
    (keepVector ℂ (linearDegree F L (n := n)) n n A (linearVector F L n lam)).val =
      ∏ o, diagramExpression
        (fun j => keepVariables ℂ n A (linearPower F L n o j)) (lam.val o).transpose := by
  rw [keepVector_val ℂ (linearDegree F L (n := n)) n n
    (fun o => (linearDegree_bounds F L o).1)]
  change keepVariables ℂ n A
    (∏ o, diagramExpression (linearPower F L n o) (lam.val o).transpose) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro o _
  exact map_diagramExpression ((keepVariables ℂ n A).restrictScalars ℚ) _ _

omit h hb in
theorem projected_unitaryExpression (A : Finset (UnitaryOrbits F L n)) (lam : UnitaryLabels F L n) :
    (keepVector ℂ (unitaryDegree F L (n := n)) n n A (unitaryVector F L n lam)).val =
      (-1 : ℂ) ^ unitarySignExponent F L n lam •
        ∏ o, diagramExpression
          (fun j => keepVariables ℂ n A (unitaryPower F L n o j)) (lam.val o).transpose := by
  rw [keepVector_val ℂ (unitaryDegree F L (n := n)) n n
    (fun o => (unitaryDegree_bounds F L o).1)]
  change keepVariables ℂ n A
    ((-1 : ℂ) ^ unitarySignExponent F L n lam •
      ∏ o, diagramExpression (unitaryPower F L n o) (lam.val o).transpose) = _
  rw [map_smul, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro o _
  exact map_diagramExpression ((keepVariables ℂ n A).restrictScalars ℚ) _ _

end Feit.FiniteDualGreenSupportProjectionR6
