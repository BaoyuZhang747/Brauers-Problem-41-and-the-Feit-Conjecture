import Feit.CenteredLinearPolynomialCoordinatesR6
import Feit.CenteredUnitaryPolynomialCoordinatesR6

/-! The sparse product vector is the same literal polynomial at every
normal element.  Consequently a single fixed vector has the actual shifted
GL/GU theta average computed by the factor eta/transpose-coordinate product.
No ambient character identification, allocation conclusion or target
multiplicity is a premise. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.CenteredPolynomialProductAverageR6
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3 FiniteHomogeneousSymmetricR3
open CenteredThetaPolynomialProductR6 CenteredThetaFunctionalComparisonR6
open CenteredFactorPartitionR6

namespace Linear
open CenteredScalarCentralizerPairR6 CenteredLinearPolynomialCoordinatesR6
open CenteredScalarProductCoordinatesR6.Linear CenteredUnipotentHeisenbergR2
variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hn : 1 ≤ dimension lengths)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : Fˣ) (hx : x ≠ 1)
  (P : ∀ b : Weight (color lengths s₀), space ℂ (dimension lengths) (fiberDegree lengths s₀ b))

theorem productVector_eq (u v : productNormal F lengths s₀) :
    productVector F L lengths s₀ hn hJordan x hx u P =
      productVector F L lengths s₀ hn hJordan x hx v P := by
  apply Subtype.ext
  rw [productVector_val, productVector_val]

local instance : Fintype (productNormal F lengths s₀) := Fintype.ofFinite _

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)

include hs in
theorem fixed_theta_average :
    (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ *
      ∑ v : productNormal F lengths s₀, (productTheta F lengths s₀ p v⁻¹ : ℂ) *
        (FiniteDualGreenCoordinatesR3.linearBasis h hb F L (dimension lengths)).repr
          (productVector F L lengths s₀ hn hJordan x hx 1 P)
          (shiftedIndex F L lengths s₀ hJordan x v.val) =
      CenteredThetaPolynomialProductR6.Linear.polynomialAverage lengths s₀ F L hJordan p h hb
        (dimension lengths) (fiber_degree_le F L lengths s₀ hn hJordan x hx 1) P := by
  calc
    _ = (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ *
        ∑ v : productNormal F lengths s₀, (productTheta F lengths s₀ p v⁻¹ : ℂ) *
          (FiniteDualGreenCoordinatesR3.linearBasis h hb F L (dimension lengths)).repr
            (productVector F L lengths s₀ hn hJordan x hx v P)
            (shiftedIndex F L lengths s₀ hJordan x v.val) := by
      apply congrArg (fun z : ℂ => (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro v _
      exact congrArg (fun z => (productTheta F lengths s₀ p v⁻¹ : ℂ) *
        (FiniteDualGreenCoordinatesR3.linearBasis h hb F L (dimension lengths)).repr z
          (shiftedIndex F L lengths s₀ hJordan x v.val))
        (productVector_eq F L lengths s₀ hn hJordan x hx P 1 v)
    _ = _ := productVector_theta_average F L lengths s₀ hn hJordan x hx P h hb hs p _

include hs in
theorem fixed_theta_coordinates
    (hp : ∀ s, 0 < lengths s)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
    (hm : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan) :
    (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ *
      ∑ v : productNormal F lengths s₀, (productTheta F lengths s₀ p v⁻¹ : ℂ) *
        (FiniteDualGreenCoordinatesR3.linearBasis h hb F L (dimension lengths)).repr
          (productVector F L lengths s₀ hn hJordan x hx 1 P)
          (shiftedIndex F L lengths s₀ hJordan x v.val) =
      ∏ b, ((eta F (fiberLengths lengths s₀ b) p).degree : ℂ) *
        transposeCoefficient h hb ht (Nat.card F) (dimension lengths) (fiberDegree lengths s₀ b)
          (fiber_degree_le F L lengths s₀ hn hJordan x hx 1 b)
          (fiberPartition lengths hp s₀ b) (P b) := by
  rw [fixed_theta_average F L lengths s₀ hn hJordan x hx P p h hb hs]
  exact CenteredThetaPolynomialProductR6.Linear.polynomialAverage_coordinates lengths s₀ F L hJordan
    p h hb (dimension lengths) _ P hp ht hs hdual hGL hm

end Linear

namespace Unitary
open CenteredUnitaryScalarPairR6 CenteredUnitaryPolynomialCoordinatesR6
open CenteredScalarProductCoordinatesR6.Unitary CenteredUnitaryHeisenbergR3
open CenteredUnitaryScalarCentralizerR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (e : K →ₐ[F] L)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : normOneUnits F K hquad) (hx : x ≠ 1)
  (P : ∀ b : Weight (color lengths s₀), space ℂ (dimension lengths) (fiberDegree lengths s₀ b))

theorem productVector_eq (u v : productNormal F K hquad lengths s₀) :
    productVector F K hquad L e lengths s₀ hp hJordan x hx u P =
      productVector F K hquad L e lengths s₀ hp hJordan x hx v P := by
  apply Subtype.ext
  rw [productVector_val, productVector_val]

local instance : Finite (ProductFirst F K hquad lengths s₀) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Fintype (productNormal F K hquad lengths s₀) := Fintype.ofFinite _

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)

include hs in
theorem fixed_theta_average :
    (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ *
      ∑ v : productNormal F K hquad lengths s₀, (productTheta F K hquad lengths s₀ p v⁻¹ : ℂ) *
        (FiniteDualGreenCoordinatesR3.unitaryBasis h hb F L (dimension lengths)).repr
          (productVector F K hquad L e lengths s₀ hp hJordan x hx 1 P)
          (shiftedIndex F K hquad L e lengths s₀ hp hJordan x v.val) =
      CenteredThetaPolynomialProductR6.Unitary.polynomialAverage lengths s₀ F K hquad L e hJordan p h hb
        (dimension lengths) (fiber_degree_le F K hquad L e lengths s₀ hp hJordan x hx 1) P := by
  calc
    _ = (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ *
        ∑ v : productNormal F K hquad lengths s₀, (productTheta F K hquad lengths s₀ p v⁻¹ : ℂ) *
          (FiniteDualGreenCoordinatesR3.unitaryBasis h hb F L (dimension lengths)).repr
            (productVector F K hquad L e lengths s₀ hp hJordan x hx v P)
            (shiftedIndex F K hquad L e lengths s₀ hp hJordan x v.val) := by
      apply congrArg (fun z : ℂ => (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ * z)
      apply Finset.sum_congr rfl
      intro v _
      exact congrArg (fun z => (productTheta F K hquad lengths s₀ p v⁻¹ : ℂ) *
        (FiniteDualGreenCoordinatesR3.unitaryBasis h hb F L (dimension lengths)).repr z
          (shiftedIndex F K hquad L e lengths s₀ hp hJordan x v.val))
        (productVector_eq F K hquad L e lengths s₀ hp hJordan x hx P 1 v)
    _ = _ := productVector_theta_average F K hquad L e lengths s₀ hp hJordan x hx P h hb hs p _

include hs in
theorem fixed_theta_coordinates
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
    (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan) :
    (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ *
      ∑ v : productNormal F K hquad lengths s₀, (productTheta F K hquad lengths s₀ p v⁻¹ : ℂ) *
        (FiniteDualGreenCoordinatesR3.unitaryBasis h hb F L (dimension lengths)).repr
          (productVector F K hquad L e lengths s₀ hp hJordan x hx 1 P)
          (shiftedIndex F K hquad L e lengths s₀ hp hJordan x v.val) =
      ∏ b, (((eta F K hquad (fiberLengths lengths s₀ b) p).degree : ℂ) *
        (-1 : ℂ)^(fiberDegree lengths s₀ b / 2 +
          StaircaseSchurCoefficientR3.statistic (fiberPartition lengths hp s₀ b))) *
        transposeCoefficient h hb ht (-(Nat.card F : ℤ)) (dimension lengths) (fiberDegree lengths s₀ b)
          (fiber_degree_le F K hquad L e lengths s₀ hp hJordan x hx 1 b)
          (fiberPartition lengths hp s₀ b) (P b) := by
  rw [fixed_theta_average F K hquad L e lengths s₀ hp hJordan x hx P p h hb hs]
  exact CenteredThetaPolynomialProductR6.Unitary.polynomialAverage_coordinates lengths s₀
    F K hquad L e hJordan p h hb (dimension lengths) _ P hp ht hs hdual hGU hm

end Unitary
end Feit.CenteredPolynomialProductAverageR6
