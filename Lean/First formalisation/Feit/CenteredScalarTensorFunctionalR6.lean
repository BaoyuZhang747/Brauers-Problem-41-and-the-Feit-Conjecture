import Feit.CenteredPolynomialProductAverageR6
import Feit.CenteredScalarEtaDegreeProductR6
import Feit.CenteredScalarGreenFunctionalR6
import Feit.CenteredUnitaryGreenFunctionalR6

/-! The existing actual shifted Green/theta linear functional, evaluated on
a literal scalar-fiber polynomial product, equals the genuine etaH degree
times its proved factor transpose-coordinates.  This exposes the tensor
calculation in the same functional used by the original two-alphabet etaH
pairing.  The GU sign is retained; no canonical-rho identification or target
multiplicity is supplied. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CenteredScalarTensorFunctionalR6
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3 FiniteHomogeneousSymmetricR3
open CenteredThetaPolynomialProductR6 CenteredThetaFunctionalComparisonR6
open CenteredFactorPartitionR6

namespace Linear
open CenteredScalarCentralizerPairR6 CenteredLinearPolynomialCoordinatesR6
open CenteredScalarCentralizerHeisenbergR6
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hn : 1 ≤ dimension lengths)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : Fˣ) (hx : x ≠ 1)
  (P : ∀ b : Weight (color lengths s₀), space ℂ (dimension lengths) (fiberDegree lengths s₀ b))
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hp : ∀ s, 0 < lengths s)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hm : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)

include hs hdual hGL hm in
theorem coefficientFunctional_product :
    CenteredScalarGreenFunctionalR6.coefficientFunctional F lengths s₀ p x L hJordan h hb
      (productVector F L lengths s₀ hn hJordan x hx 1 P) =
      ((etaH F lengths s₀ p x hx).degree : ℂ) *
        ∏ b, transposeCoefficient h hb ht (Nat.card F) (dimension lengths) (fiberDegree lengths s₀ b)
          (fiber_degree_le F L lengths s₀ hn hJordan x hx 1 b)
          (fiberPartition lengths hp s₀ b) (P b) := by
  rw [CenteredScalarGreenFunctionalR6.coefficientFunctional_apply]
  rw [CenteredPolynomialProductAverageR6.Linear.fixed_theta_coordinates F L lengths s₀ hn hJordan
    x hx P p h hb hs hp ht hdual hGL hm, Finset.prod_mul_distrib]
  rw [← Nat.cast_prod, ← CenteredScalarEtaDegreeProductR6.Linear.etaH_degree_product F lengths s₀ p x hx]

end Linear

namespace Unitary
open CenteredUnitaryScalarPairR6 CenteredUnitaryPolynomialCoordinatesR6
open CenteredUnitaryScalarHeisenbergR6 CenteredUnitaryScalarCentralizerR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (e : K →ₐ[F] L)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : normOneUnits F K hquad) (hx : x ≠ 1)
  (P : ∀ b : Weight (color lengths s₀), space ℂ (dimension lengths) (fiberDegree lengths s₀ b))
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)

include hs hdual hGU hm in
theorem coefficientFunctional_product :
    CenteredUnitaryGreenFunctionalR6.coefficientFunctional F K hquad lengths s₀ p x hp L e hJordan h hb
      (productVector F K hquad L e lengths s₀ hp hJordan x hx 1 P) =
      ((etaH F K hquad lengths s₀ p x hx).degree : ℂ) *
        (∏ b : Weight (color lengths s₀), (-1 : ℂ)^(fiberDegree lengths s₀ b / 2 +
          StaircaseSchurCoefficientR3.statistic (fiberPartition lengths hp s₀ b))) *
        ∏ b, transposeCoefficient h hb ht (-(Nat.card F : ℤ)) (dimension lengths) (fiberDegree lengths s₀ b)
          (fiber_degree_le F K hquad L e lengths s₀ hp hJordan x hx 1 b)
          (fiberPartition lengths hp s₀ b) (P b) := by
  rw [CenteredUnitaryGreenFunctionalR6.coefficientFunctional_apply]
  rw [CenteredPolynomialProductAverageR6.Unitary.fixed_theta_coordinates F K hquad L e lengths s₀ hp hJordan
    x hx P p h hb hs ht hdual hGU hm]
  simp only [Finset.prod_mul_distrib]
  rw [← Nat.cast_prod, ← CenteredScalarEtaDegreeProductR6.Unitary.etaH_degree_product F K hquad lengths s₀ p x hx]

end Unitary
end Feit.CenteredScalarTensorFunctionalR6
