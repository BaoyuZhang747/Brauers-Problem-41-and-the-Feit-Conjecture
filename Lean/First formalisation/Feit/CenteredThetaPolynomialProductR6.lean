import Feit.CenteredThetaFunctionalComparisonR6
import Feit.CenteredScalarNormalProductR6

/-! The actual product-normal theta average of products of normalized local
HL polynomial coordinates equals the product of the genuine factor theta
functionals, hence the product of the proved transpose-coordinate formulas.
No assertion that an ambient shifted character is such a product is supplied.
Every factor is an actual color fiber, even when the complementary color is
absent. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CenteredThetaPolynomialProductR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open FiniteHomogeneousSymmetricR3 CenteredThetaCoefficientFunctionalR6
open CenteredThetaSchurAverageR6 CenteredThetaFunctionalComparisonR6
open CenteredFactorPartitionR6 CenteredScalarFiberCoordinatesR5
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3

def pointCoefficient
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (Q : ℚ) (n d : ℕ) (hdn : d ≤ n) (mu : PartitionOf d) (P : space ℂ n d) : ℂ :=
  algebraMap ℚ ℂ (Q ^ FiniteGreenAlphabetR3.partitionStatistic mu.val) *
    SpecializedHallLittlewoodBasisR3.coefficients h hb
      ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹))
      P ((allEquiv n d hdn).symm mu)

theorem coefficientFunctional_point
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (Q : ℚ) (n d : ℕ) (hdn : d ≤ n)
    {U : Type*} [Fintype U] (c : ℂ) (a : U → ℂ) (mu : U → PartitionOf d)
    (P : space ℂ n d) :
    coefficientFunctional h hb Q n d hdn c a mu P =
      c * ∑ u, a u * pointCoefficient h hb Q n d hdn (mu u) P := by
  rw [coefficientFunctional_apply]
  simp only [pointCoefficient, mul_assoc]

variable {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)

abbrev fiberDegree (b : Weight (color lengths s₀)) : ℕ := ∑ s, fiberLengths lengths s₀ b s

theorem fiberDegree_pos (b : Weight (color lengths s₀)) : 0 < fiberDegree lengths s₀ b := by
  rcases b.property with ⟨i, hi⟩
  let j := (fiberIndexEquiv lengths s₀ b).symm ⟨i, hi⟩
  exact (Nat.zero_lt_of_lt j.2.isLt).trans_le
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.1))

namespace Linear
open CenteredScalarCentralizerPairR6 CenteredUnipotentHeisenbergR2
variable (F : Type) [Field F] [Finite F]
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (n : ℕ) (hdn : ∀ b, fiberDegree lengths s₀ b ≤ n)
  (P : ∀ b, space ℂ n (fiberDegree lengths s₀ b))

local instance : Fintype (productNormal F lengths s₀) := Fintype.ofFinite _
local instance (b : Weight (color lengths s₀)) :
    Fintype (normal F (fiberLengths lengths s₀ b)) := Fintype.ofFinite _

def polynomialAverage : ℂ :=
  (Nat.card (productNormal F lengths s₀) : ℂ)⁻¹ *
    ∑ u : productNormal F lengths s₀, (productTheta F lengths s₀ p u⁻¹ : ℂ) *
      ∏ b, pointCoefficient h hb (Nat.card F) n (fiberDegree lengths s₀ b) (hdn b)
        (linearNormalPartition F (fiberLengths lengths s₀ b) L hJordan
          (fiberDegree_pos lengths s₀ b) (normalCoordinate F lengths s₀ b u)) (P b)

theorem polynomialAverage_functionals :
    polynomialAverage lengths s₀ F L hJordan p h hb n hdn P =
      ∏ b, linearThetaFunctional F (fiberLengths lengths s₀ b) L hJordan
        (fiberDegree_pos lengths s₀ b) p h hb n (hdn b) (P b) := by
  rw [polynomialAverage, CenteredScalarNormalProductR6.Linear.theta_average_product F lengths s₀ p
    (fun b v => pointCoefficient h hb (Nat.card F) n (fiberDegree lengths s₀ b) (hdn b)
      (linearNormalPartition F (fiberLengths lengths s₀ b) L hJordan
        (fiberDegree_pos lengths s₀ b) v) (P b))]
  apply Finset.prod_congr rfl
  intro b _
  exact (coefficientFunctional_point h hb (Nat.card F) n (fiberDegree lengths s₀ b) (hdn b)
    (Nat.card (normal F (fiberLengths lengths s₀ b)) : ℂ)⁻¹
    (fun u => (theta F (fiberLengths lengths s₀ b) p u⁻¹ : ℂ))
    (linearNormalPartition F (fiberLengths lengths s₀ b) L hJordan
      (fiberDegree_pos lengths s₀ b)) (P b)).symm

theorem polynomialAverage_coordinates
    (hp : ∀ s, 0 < lengths s)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
    (hm : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan) :
    polynomialAverage lengths s₀ F L hJordan p h hb n hdn P =
      ∏ b, ((eta F (fiberLengths lengths s₀ b) p).degree : ℂ) *
        transposeCoefficient h hb ht (Nat.card F) n (fiberDegree lengths s₀ b) (hdn b)
          (fiberPartition lengths hp s₀ b) (P b) := by
  rw [polynomialAverage_functionals]
  apply Finset.prod_congr rfl
  intro b _
  rw [linearThetaFunctional_eq F (fiberLengths lengths s₀ b) L hJordan
    (fiberDegree_pos lengths s₀ b) p h hb ht n (hdn b)
    (fiber_positive lengths hp s₀ b) hs hdual hGL hm]
  rfl

end Linear

namespace Unitary
open CenteredUnitaryScalarPairR6 CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (n : ℕ) (hdn : ∀ b, fiberDegree lengths s₀ b ≤ n)
  (P : ∀ b, space ℂ n (fiberDegree lengths s₀ b))

local instance : Finite (ProductFirst F K hquad lengths s₀) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance
local instance : Fintype (productNormal F K hquad lengths s₀) := Fintype.ofFinite _
local instance (b : Weight (color lengths s₀)) :
    Fintype (normal F K hquad (fiberLengths lengths s₀ b)) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  exact Fintype.ofFinite _

def polynomialAverage : ℂ :=
  (Nat.card (productNormal F K hquad lengths s₀) : ℂ)⁻¹ *
    ∑ u : productNormal F K hquad lengths s₀, (productTheta F K hquad lengths s₀ p u⁻¹ : ℂ) *
      ∏ b, pointCoefficient h hb (-(Nat.card F : ℚ)) n (fiberDegree lengths s₀ b) (hdn b)
        (unitaryNormalPartition F K hquad (fiberLengths lengths s₀ b) L e hJordan
          (fiberDegree_pos lengths s₀ b) (normalCoordinate F K hquad lengths s₀ b u)) (P b)

theorem polynomialAverage_functionals :
    polynomialAverage lengths s₀ F K hquad L e hJordan p h hb n hdn P =
      ∏ b, unitaryThetaFunctional F K hquad (fiberLengths lengths s₀ b) L e hJordan
        (fiberDegree_pos lengths s₀ b) p h hb n (hdn b) (P b) := by
  rw [polynomialAverage, CenteredScalarNormalProductR6.Unitary.theta_average_product F K hquad lengths s₀ p
    (fun b v => pointCoefficient h hb (-(Nat.card F : ℚ)) n (fiberDegree lengths s₀ b) (hdn b)
      (unitaryNormalPartition F K hquad (fiberLengths lengths s₀ b) L e hJordan
        (fiberDegree_pos lengths s₀ b) v) (P b))]
  apply Finset.prod_congr rfl
  intro b _
  exact (coefficientFunctional_point h hb (-(Nat.card F : ℚ)) n (fiberDegree lengths s₀ b) (hdn b)
    (Nat.card (normal F K hquad (fiberLengths lengths s₀ b)) : ℂ)⁻¹
    (fun u => (theta F K hquad (fiberLengths lengths s₀ b) p u⁻¹ : ℂ))
    (unitaryNormalPartition F K hquad (fiberLengths lengths s₀ b) L e hJordan
      (fiberDegree_pos lengths s₀ b)) (P b)).symm

theorem polynomialAverage_coordinates
    (hp : ∀ s, 0 < lengths s)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
    (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan) :
    polynomialAverage lengths s₀ F K hquad L e hJordan p h hb n hdn P =
      ∏ b, (((eta F K hquad (fiberLengths lengths s₀ b) p).degree : ℂ) *
        (-1 : ℂ)^(fiberDegree lengths s₀ b / 2 +
          StaircaseSchurCoefficientR3.statistic (fiberPartition lengths hp s₀ b))) *
        transposeCoefficient h hb ht (-(Nat.card F : ℤ)) n (fiberDegree lengths s₀ b) (hdn b)
          (fiberPartition lengths hp s₀ b) (P b) := by
  rw [polynomialAverage_functionals]
  apply Finset.prod_congr rfl
  intro b _
  rw [unitaryThetaFunctional_eq F K hquad (fiberLengths lengths s₀ b) L e hJordan
    (fiberDegree_pos lengths s₀ b) p h hb ht n (hdn b)
    (fiber_positive lengths hp s₀ b) hs hdual hGU hm]
  rfl

end Unitary
end Feit.CenteredThetaPolynomialProductR6
