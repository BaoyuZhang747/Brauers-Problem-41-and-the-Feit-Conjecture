import Feit.PartitionStatisticPaddingR3

/-! Exact cancellation of the usual-label Green sign against the published
all-partition unitary sign. The surviving scalar depends on the degree and
the fixed covector partition; it is independent of the Schur test label. -/

noncomputable section
namespace Feit.ThetaSchurEnnolaSignR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open StaircaseSchurCoefficientR3 HallLittlewoodSchurTriangularityR3

theorem neg_one_power_square {R : Type*} [CommRing R] (k : ℕ) :
    (-1 : R)^k * (-1 : R)^k = 1 := by
  rw [← mul_pow]
  simp

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  {R : Type*} [CommRing R] (q : R) {d : ℕ} (nu mu : PartitionOf d)

theorem greenSign_signedTranspose :
    (-1 : R)^(d/2 + FiniteGreenAlphabetR3.partitionStatistic nu.val.transpose) *
        signedTransposeCoefficient h hb q nu mu =
      (-1 : R)^(d/2 + statistic mu) *
        evaluatedCoefficient h hb (-q)
          ((partitionEquiv d).symm (partitionTranspose nu)) ((partitionEquiv d).symm mu) := by
  have hs : FiniteGreenAlphabetR3.partitionStatistic nu.val.transpose =
      statistic (partitionTranspose nu) :=
    PartitionStatisticPaddingR3.partitionStatistic_eq_staircaseStatistic (partitionTranspose nu)
  rw [hs, signedTransposeCoefficient, pow_add, pow_add, pow_add]
  calc
    _ = (-1 : R)^(d/2) *
        ((-1 : R)^statistic (partitionTranspose nu) * (-1 : R)^statistic (partitionTranspose nu)) *
        (-1 : R)^statistic mu *
        evaluatedCoefficient h hb (-q)
          ((partitionEquiv d).symm (partitionTranspose nu)) ((partitionEquiv d).symm mu) := by ring
    _ = _ := by rw [neg_one_power_square]; ring

end Feit.ThetaSchurEnnolaSignR6
