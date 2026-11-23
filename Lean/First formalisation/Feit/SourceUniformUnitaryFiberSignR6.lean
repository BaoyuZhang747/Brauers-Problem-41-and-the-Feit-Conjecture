import Feit.SourceCovectorPartitionStatisticsR6
import Feit.CenteredThetaPolynomialProductR6
import Feit.SourceUniformAllocationShapesR6

/-! The exact original GU global sign and its actual scalar-fiber theta
normalizations form a nonzero rational scalar. This shifted sign need not
equal one. No character value or coefficient evaluation is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformUnitaryFiberSignR6
open CenteredUnipotentCharacterValuesR2 CenteredScalarFiberCoordinatesR5
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open CenteredThetaPolynomialProductR6 CenteredFactorPartitionR6
open OrdinaryUniformTorusLabelR6 StaircaseYoungDiagramsR2 FiniteGreenAlphabetR3
open SourceUniformNilpotentPartitionR6 SourceUniformAllocationShapesR6

variable (k a : ℕ) (ha : 0 < a) (hp : ∀ s, 0 < uniformLengths k a s)

def sign : ℚ :=
  (-1 : ℚ)^(rank k a / 2 + k * partitionStatistic (staircase a)) *
    ∏ b : Weight (color (uniformLengths k a) (shortest a ha)),
      (-1 : ℚ)^(fiberDegree (uniformLengths k a) (shortest a ha) b / 2 +
        StaircaseSchurCoefficientR3.statistic
          (fiberPartition (uniformLengths k a) hp (shortest a ha) b))

theorem sign_ne_zero : sign k a ha hp ≠ 0 := by
  unfold sign
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ =>
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

theorem sign_mul_self : sign k a ha hp * sign k a ha hp = 1 := by
  unfold sign
  rw [mul_mul_mul_comm, ThetaSchurEnnolaSignR6.neg_one_power_square,
    one_mul, ← Finset.prod_mul_distrib]
  simp only [ThetaSchurEnnolaSignR6.neg_one_power_square, Finset.prod_const_one]

theorem cast_sign :
    (sign k a ha hp : ℂ) =
      (-1 : ℂ)^(rank k a / 2 + k * partitionStatistic (staircase a)) *
        ∏ b : Weight (color (uniformLengths k a) (shortest a ha)),
          (-1 : ℂ)^(fiberDegree (uniformLengths k a) (shortest a ha) b / 2 +
            StaircaseSchurCoefficientR3.statistic
              (fiberPartition (uniformLengths k a) hp (shortest a ha) b)) := by
  unfold sign
  push_cast
  rfl

theorem exists_rational_sign : ∃ δ : ℚ, δ ≠ 0 ∧
    (-1 : ℂ)^(rank k a / 2 + k * partitionStatistic (staircase a)) *
      (∏ b : Weight (color (uniformLengths k a) (shortest a ha)),
        (-1 : ℂ)^(fiberDegree (uniformLengths k a) (shortest a ha) b / 2 +
          StaircaseSchurCoefficientR3.statistic
            (fiberPartition (uniformLengths k a) hp (shortest a ha) b))) = δ :=
  ⟨sign k a ha hp, sign_ne_zero k a ha hp, (cast_sign k a ha hp).symm⟩

end Feit.SourceUniformUnitaryFiberSignR6
