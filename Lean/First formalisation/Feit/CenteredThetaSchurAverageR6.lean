import Feit.UnipotentGreenSchurValuesR6
import Feit.StandardInductionUnipotentR6
import Feit.CenteredLinearFactorMultiplicityR6
import Feit.CenteredUnitaryFactorMultiplicityR6

/-! Actual centered normal theta averages of the explicit normalized local
Schur--Hall--Littlewood coefficient. All matrix unipotence follows from the
constructed filtered inclusion; the actual Green-character comparison and
old all-partition multiplicity input remain explicit. No theta-functional
comparison or target manuscript multiplicity is supplied as an input. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.CenteredThetaSchurAverageR6
open PartitionJordanStringsR3 SingleAlphabetGreenNormalizationR6
open UnipotentGreenSchurValuesR6 StandardInductionUnipotentR6

section Linear
open CenteredUnipotentHeisenbergR2 CenteredFactorPartitionR6
variable (F : Type) [Field F] [Finite F]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hn : 0 < ∑ s, lengths s)

local instance : Fintype (normal F lengths) := Fintype.ofFinite _

def linearNormalPartition (u : normal F lengths) : PartitionOf (∑ s, lengths s) :=
  linearPartitionN F L hJordan (∑ s, lengths s) hn
    (StandardLinearInductionR3.inclusion F lengths (∑ s, lengths s) rfl u.val)
    (linear_inclusion F lengths (∑ s, lengths s) rfl u.val)

variable (hp : ∀ s, 0 < lengths s) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hm : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)

include hs hdual hGL hm in
theorem linear_theta_average (lam : PartitionOf (∑ s, lengths s)) :
    (Nat.card (normal F lengths) : ℂ)⁻¹ *
      ∑ u : normal F lengths, (theta F lengths p u⁻¹ : ℂ) *
        (schurHLValue h hb (Nat.card F) (∑ s, lengths s) lam
          (linearNormalPartition F lengths L hJordan hn u) : ℂ) =
      ((eta F lengths p).degree : ℂ) *
        ((HallLittlewoodSchurTriangularityR3.evaluatedCoefficient h hb (Nat.card F : ℤ)
          ((PartitionShapeEquivalenceR3.partitionEquiv (∑ s, lengths s)).symm
            (PartitionShapeEquivalenceR3.partitionTranspose lam))
          ((PartitionShapeEquivalenceR3.partitionEquiv (∑ s, lengths s)).symm
            (partition lengths hp)) : ℤ) : ℂ) := by
  rw [← CenteredLinearFactorMultiplicityR6.theta_average_coefficient F lengths hp p
    h hb hJordan hGL hm L hn lam]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  exact (linearCharacter_schur F L hJordan (∑ s, lengths s) hn
    (StandardLinearInductionR3.inclusion F lengths (∑ s, lengths s) rfl u.val)
    (linear_inclusion F lengths (∑ s, lengths s) rfl u.val)
    h hb hs hdual hGL lam).symm

end Linear

section Unitary
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3
open CenteredFactorPartitionR6
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hn : 0 < ∑ s, lengths s)

local instance : Fintype (normal F K hquad lengths) := Fintype.ofFinite _

def unitaryNormalPartition (u : normal F K hquad lengths) : PartitionOf (∑ s, lengths s) :=
  unitaryPartition F K hquad L e hJordan (∑ s, lengths s) (Nat.succ_le_of_lt hn)
    (StandardUnitaryInductionR3.inclusion F K hquad lengths (∑ s, lengths s) rfl u.val)
    (unitary_inclusion F K hquad lengths (∑ s, lengths s) rfl u.val)

variable (hp : ∀ s, 0 < lengths s) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)

include hs hdual hGU hm in
theorem unitary_theta_average_signed (lam : PartitionOf (∑ s, lengths s)) :
    (Nat.card (normal F K hquad lengths) : ℂ)⁻¹ *
      ∑ u : normal F K hquad lengths, (theta F K hquad lengths p u⁻¹ : ℂ) *
        (((-1 : ℚ)^((∑ s, lengths s)/2 + FiniteGreenAlphabetR3.partitionStatistic lam.val.transpose) *
          schurHLValue h hb (-(Nat.card F : ℚ)) (∑ s, lengths s) lam
            (unitaryNormalPartition F K hquad lengths L e hJordan hn u) : ℚ) : ℂ) =
      ((eta F K hquad lengths p).degree : ℂ) *
        ((StaircaseSchurCoefficientR3.signedTransposeCoefficient h hb (Nat.card F : ℤ)
          lam (partition lengths hp) : ℤ) : ℂ) := by
  rw [← CenteredUnitaryFactorMultiplicityR6.theta_average_coefficient F K hquad lengths hp p
    h hb hJordan hGU hm L e hn lam]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  rw [GreenFormulaCharactersR3.unitaryCharacter_apply,
    unitaryValue_schur F K hquad L e hJordan (∑ s, lengths s) (Nat.succ_le_of_lt hn)
      (StandardUnitaryInductionR3.inclusion F K hquad lengths (∑ s, lengths s) rfl u.val)
      (unitary_inclusion F K hquad lengths (∑ s, lengths s) rfl u.val)
      h hb hs hdual lam]
  rfl

end Unitary
end Feit.CenteredThetaSchurAverageR6
