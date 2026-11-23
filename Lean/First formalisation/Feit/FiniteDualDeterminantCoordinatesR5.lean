import Feit.FiniteDualDeterminantExpressionsR5
import Feit.MultialphabetDiagonalScalingR5
import Feit.FiniteDualGreenCoordinatesR3

/-! Determinant covariance in the actual normalized Green coordinates.
The literal scalar-alphabet substitution is the proved diagonal map, and
the genuine homogeneous Hall--Littlewood basis supplies its exact weight.
That weight is the degree-one character of the product of actual scalar
orbit norms to the canonical partition sizes. No matrix determinant identity
or irreducible-character covariance is supplied as an input. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteDualDeterminantCoordinatesR5
open BoundedPermutationOrbitsR3 FiniteTorusCharacterFourierR3 FiniteTorusDualOrbitsR3
open ScalarOrbitDeterminantNormR5 FiniteTorusDeterminantFourierR5
open FinitePrimaryBasisIndicesR3 MultialphabetDiagonalScalingR5

section Generic
variable {T : Type*} [CommGroup T] (φ : MulAut T) (n : ℕ)
  [Fintype (BoundedOrbits φ.toEquiv n)]
  (d : BoundedOrbits φ.toEquiv n → ℕ)

/-- The actual scalar norm product of a primary basis index. -/
def indexNorm (i : Index d n) : fixedTorus φ 1 :=
  ∏ o, boundedNorm φ o ^ (labels d n i o).card

theorem scaleWeight_eq (ell : Characters φ 1 ℂ) (i : Index d n) :
    scaleWeight d n n (fun o => (ell (boundedNorm φ o) : ℂ)) i =
      (ell (indexNorm φ n d i) : ℂ) := by
  classical
  rw [scaleWeight_labels]
  simp only [indexNorm, map_prod, map_pow, Units.coe_prod, Units.val_pow_eq_pow_val]
  rfl

end Generic

section Concrete
open FiniteTorusDualLabelsR3 FiniteScalarFrobeniusOrbitsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open FiniteDualSchurPolynomialsR3 FiniteDualGreenCoordinatesR3
open FiniteTorusDeterminantLabelsR5 FiniteDualDeterminantExpressionsR5
open MultialphabetSymmetricCoordinatesR3 FiniteGreenMatrixValuesR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
  [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

local instance : DecidableEq (LinearOrbits F L n) := Classical.decEq _
local instance : DecidableEq (UnitaryOrbits F L n) := Classical.decEq _

theorem linearVector_twist (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (lam : LinearLabels F L n) :
    scale h hb (algebraMap ℚ ℂ) (linearDegree F L (n := n)) n n
      (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F)
      (fun o => (ell (boundedNorm (scalarFrobenius F L) o) : ℂ))
      (linearVector F L n lam) = linearVector F L n (linearLabels F L n ell lam) := by
  apply Subtype.ext
  exact linearExpression_twist F L n ell lam

theorem unitaryVector_twist (ell : Characters (inverseFrobenius F L) 1 ℂ)
    (lam : UnitaryLabels F L n) :
    scale h hb (algebraMap ℚ ℂ) (unitaryDegree F L (n := n)) n n
      (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ))
      (neg_ne_zero.mpr (fieldCard_ne_zero F))
      (fun o => (ell (boundedNorm (inverseFrobenius F L) o) : ℂ))
      (unitaryVector F L n lam) = unitaryVector F L n (unitaryLabels F L n ell lam) := by
  apply Subtype.ext
  exact unitaryExpression_twist F L n ell lam

theorem linearCoordinate_twist (ell : Characters (scalarFrobenius F L) 1 ℂ)
    (lam : LinearLabels F L n) (i : Index (linearDegree F L (n := n)) n) :
    linearCoordinate h hb F L n (linearLabels F L n ell lam) i =
      linearCoordinate h hb F L n lam i *
        (ell (indexNorm (scalarFrobenius F L) n (linearDegree F L) i) : ℂ) := by
  unfold linearCoordinate
  rw [← linearVector_twist h hb F L n ell lam]
  change (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb (algebraMap ℚ ℂ)
    (linearDegree F L (n := n)) n n (fun o => (linearDegree_bounds F L o).1)
    (Nat.card F) (fieldCard_ne_zero F)).repr _ i = _
  rw [coefficients_scale, scaleWeight_eq]
  rfl

theorem unitaryCoordinate_twist (ell : Characters (inverseFrobenius F L) 1 ℂ)
    (lam : UnitaryLabels F L n) (i : Index (unitaryDegree F L (n := n)) n) :
    unitaryCoordinate h hb F L n (unitaryLabels F L n ell lam) i =
      unitaryCoordinate h hb F L n lam i *
        (ell (indexNorm (inverseFrobenius F L) n (unitaryDegree F L) i) : ℂ) := by
  unfold unitaryCoordinate
  rw [← unitaryVector_twist h hb F L n ell lam]
  change (MultialphabetNormalizedBaseChangeR3.normalizedBasis h hb (algebraMap ℚ ℂ)
    (unitaryDegree F L (n := n)) n n (fun o => (unitaryDegree_bounds F L o).1)
    (-(Nat.card F : ℚ)) (neg_ne_zero.mpr (fieldCard_ne_zero F))).repr _ i = _
  rw [coefficients_scale, scaleWeight_eq]
  rfl

end Concrete
end Feit.FiniteDualDeterminantCoordinatesR5
