import Feit.FiniteDualSchurPolynomialsR3
import Feit.FiniteGreenCoefficientExtensionR3
import Feit.FiniteGreenMatrixValuesR3

/-! Coefficients of the fixed genuine dual-label Fourier--Schur products
in the fixed complex extension of the constructed normalized Hall--Littlewood
basis. The scalar-side parameter is Q=q for the linear case and Q=-q for
the unitary case. Only the two original integral Hall--Littlewood inputs
remain explicit. No basis, power family, class function, or irreducible
character is supplied as a replacement for these actual constructions.

This module stops at coefficient extraction and its genuine finite expansion.
Evaluation at actual matrix primary labels and a general irreducible-character
comparison are separate statements. -/

noncomputable section
open scoped BigOperators
namespace Feit.FiniteDualGreenCoordinatesR3
open FiniteTorusDualLabelsR3 FiniteScalarFrobeniusOrbitsR3
open FinitePrimaryBasisIndicesR3 MultialphabetSymmetricCoordinatesR3
open FiniteDualSchurPolynomialsR3 FiniteGreenMatrixValuesR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (F L : Type*) [Field F] [Finite F] [Field L] [IsAlgClosed L]
    [Algebra F L] [Algebra.IsAlgebraic F L] (n : ℕ)

local instance : DecidableEq (LinearOrbits F L n) := Classical.decEq _
local instance : DecidableEq (UnitaryOrbits F L n) := Classical.decEq _

def linearBasis : Module.Basis (Index (linearDegree F L (n := n)) n) ℂ
    (space ℂ (linearDegree F L (n := n)) n n) := by
  classical
  exact FiniteGreenCoefficientExtensionR3.characteristicBasis h hb (linearDegree F L (n := n)) n
    (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F) ℂ

def unitaryBasis : Module.Basis (Index (unitaryDegree F L (n := n)) n) ℂ
    (space ℂ (unitaryDegree F L (n := n)) n n) := by
  classical
  exact FiniteGreenCoefficientExtensionR3.characteristicBasis h hb (unitaryDegree F L (n := n)) n
    (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ))
    (neg_ne_zero.mpr (fieldCard_ne_zero F)) ℂ

theorem linearBasis_val (i : Index (linearDegree F L (n := n)) n) :
    (linearBasis h hb F L n i).val = MvPolynomial.map (algebraMap ℚ ℂ)
      (FiniteGreenValueCoordinatesR3.characteristicBasis h hb (linearDegree F L (n := n)) n
        (fun o => (linearDegree_bounds F L o).1) (Nat.card F) (fieldCard_ne_zero F) i).val := by
  classical
  exact FiniteGreenCoefficientExtensionR3.characteristicBasis_val h hb _ _ _ _ _ ℂ i

theorem unitaryBasis_val (i : Index (unitaryDegree F L (n := n)) n) :
    (unitaryBasis h hb F L n i).val = MvPolynomial.map (algebraMap ℚ ℂ)
      (FiniteGreenValueCoordinatesR3.characteristicBasis h hb (unitaryDegree F L (n := n)) n
        (fun o => (unitaryDegree_bounds F L o).1) (-(Nat.card F : ℚ))
        (neg_ne_zero.mpr (fieldCard_ne_zero F)) i).val := by
  classical
  exact FiniteGreenCoefficientExtensionR3.characteristicBasis_val h hb _ _ _ _ _ ℂ i

def linearCoordinate (lam : LinearLabels F L n) (i : Index (linearDegree F L (n := n)) n) : ℂ :=
  (linearBasis h hb F L n).repr (linearVector F L n lam) i

def unitaryCoordinate (lam : UnitaryLabels F L n) (i : Index (unitaryDegree F L (n := n)) n) : ℂ :=
  (unitaryBasis h hb F L n).repr (unitaryVector F L n lam) i

theorem linear_expansion (lam : LinearLabels F L n) :
    ∑ i, linearCoordinate h hb F L n lam i • linearBasis h hb F L n i =
      linearVector F L n lam := by
  classical
  exact (linearBasis h hb F L n).sum_repr _

theorem unitary_expansion (lam : UnitaryLabels F L n) :
    ∑ i, unitaryCoordinate h hb F L n lam i • unitaryBasis h hb F L n i =
      unitaryVector F L n lam := by
  classical
  exact (unitaryBasis h hb F L n).sum_repr _

end Feit.FiniteDualGreenCoordinatesR3
