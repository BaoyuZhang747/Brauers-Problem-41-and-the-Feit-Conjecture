import Feit.SourceCovectorPartitionStatisticsR6
import Feit.CenteredThetaPolynomialProductR6
import Feit.SourceUniformAllocationShapesR6

/-! The exact original unequal GU global sign and its actual scalar-fiber theta
normalizations form a nonzero rational scalar. This shifted sign need not
equal one. No character value or coefficient evaluation is assumed. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalUnitaryFiberSignR6
open CenteredUnipotentCharacterValuesR2 CenteredScalarFiberCoordinatesR5
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open CenteredThetaPolynomialProductR6 CenteredFactorPartitionR6
open FiniteSourceTwoColourTorusR6 StaircaseYoungDiagramsR2 FiniteGreenAlphabetR3
open SourceUniformNilpotentPartitionR6 SourceUniformAllocationShapesR6

variable (k a b : ℕ) (ha : 0 < a) (hp : ∀ s, 0 < OrdinaryUnequalLengthsR6.lengths k a b s)

def sign : ℚ :=
  (-1 : ℚ)^(rank k a b / 2 + k * partitionStatistic (staircase a) + k * partitionStatistic (staircase b)) *
    ∏ c : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)),
      (-1 : ℚ)^(fiberDegree (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c / 2 +
        StaircaseSchurCoefficientR3.statistic
          (fiberPartition (OrdinaryUnequalLengthsR6.lengths k a b) hp (shortest a ha) c))

theorem sign_ne_zero : sign k a b ha hp ≠ 0 := by
  unfold sign
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr (fun _ _ =>
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

theorem sign_mul_self : sign k a b ha hp * sign k a b ha hp = 1 := by
  unfold sign
  rw [mul_mul_mul_comm, ThetaSchurEnnolaSignR6.neg_one_power_square,
    one_mul, ← Finset.prod_mul_distrib]
  simp only [ThetaSchurEnnolaSignR6.neg_one_power_square, Finset.prod_const_one]

theorem cast_sign :
    (sign k a b ha hp : ℂ) =
      (-1 : ℂ)^(rank k a b / 2 + k * partitionStatistic (staircase a) + k * partitionStatistic (staircase b)) *
        ∏ c : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)),
          (-1 : ℂ)^(fiberDegree (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c / 2 +
            StaircaseSchurCoefficientR3.statistic
              (fiberPartition (OrdinaryUnequalLengthsR6.lengths k a b) hp (shortest a ha) c)) := by
  unfold sign
  push_cast
  rfl

theorem exists_rational_sign : ∃ δ : ℚ, δ ≠ 0 ∧
    (-1 : ℂ)^(rank k a b / 2 + k * partitionStatistic (staircase a) + k * partitionStatistic (staircase b)) *
      (∏ c : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)),
        (-1 : ℂ)^(fiberDegree (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c / 2 +
          StaircaseSchurCoefficientR3.statistic
            (fiberPartition (OrdinaryUnequalLengthsR6.lengths k a b) hp (shortest a ha) c))) = δ :=
  ⟨sign k a b ha hp, sign_ne_zero k a b ha hp, (cast_sign k a b ha hp).symm⟩

end Feit.SourceUnequalUnitaryFiberSignR6
