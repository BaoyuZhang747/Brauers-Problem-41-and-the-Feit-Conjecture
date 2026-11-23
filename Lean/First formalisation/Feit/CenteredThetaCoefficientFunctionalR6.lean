import Feit.CenteredThetaSchurStabilityR6

/-! A genuine complex-linear functional built from the literal actual
theta finite sum and the constructed specialized HL coordinate maps.
Its Schur evaluations are deductions of the actual group averages. No
functional comparison or value on arbitrary polynomials is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.CenteredThetaCoefficientFunctionalR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3
open FiniteHomogeneousSymmetricR3 SingleAlphabetGreenNormalizationR6
open CenteredThetaSchurStabilityR6 CenteredThetaSchurAverageR6

section Generic
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (Q : ℚ) (n d : ℕ) (hdn : d ≤ n)
  {U : Type*} [Fintype U] (c : ℂ) (a : U → ℂ) (mu : U → PartitionOf d)

def coefficientFunctional : space ℂ n d →ₗ[ℂ] ℂ :=
  c • ∑ u, (a u * algebraMap ℚ ℂ (Q ^ FiniteGreenAlphabetR3.partitionStatistic (mu u).val)) •
    (Finsupp.lapply ((allEquiv n d hdn).symm (mu u))).comp
      (SpecializedHallLittlewoodBasisR3.basis h hb
        ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹)) n d).repr.toLinearMap

theorem coefficientFunctional_apply (p : space ℂ n d) :
    coefficientFunctional h hb Q n d hdn c a mu p =
      c * ∑ u, a u * algebraMap ℚ ℂ (Q ^ FiniteGreenAlphabetR3.partitionStatistic (mu u).val) *
        SpecializedHallLittlewoodBasisR3.coefficients h hb
          ((algebraMap ℚ ℂ).comp (SpecializedHallLittlewoodBasisR3.parameterEvaluation Q⁻¹))
          p ((allEquiv n d hdn).symm (mu u)) := by
  simp only [coefficientFunctional, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_eq_mul, LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe,
    SpecializedHallLittlewoodBasisR3.coefficients]

theorem coefficientFunctional_schur
    (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h) (lam : PartitionOf d) :
    coefficientFunctional h hb Q n d hdn c a mu
      (FiniteSchurHomogeneityR3.schurVector ℂ n d ((allEquiv n d hdn).symm lam)) =
      c * ∑ u, a u * (schurHLValue h hb Q d lam (mu u) : ℂ) := by
  rw [coefficientFunctional_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  rw [← complexSchurHLValue_eq h hb hs Q n d hdn lam (mu u)]
  simp only [complexSchurHLValue, mul_assoc]

theorem coefficientFunctional_scaled_schur
    (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h) (r : ℚ) (lam : PartitionOf d) :
    (r : ℂ) * coefficientFunctional h hb Q n d hdn c a mu
      (FiniteSchurHomogeneityR3.schurVector ℂ n d ((allEquiv n d hdn).symm lam)) =
      c * ∑ u, a u * ((r * schurHLValue h hb Q d lam (mu u) : ℚ) : ℂ) := by
  rw [coefficientFunctional_schur h hb Q n d hdn c a mu hs lam]
  simp only [Rat.cast_mul]
  rw [mul_left_comm (r : ℂ) c, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  ring

end Generic

section Linear
open CenteredUnipotentHeisenbergR2 CenteredFactorPartitionR6
variable (F : Type) [Field F] [Finite F]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hn : 0 < ∑ s, lengths s) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (n : ℕ) (hdn : (∑ s, lengths s) ≤ n)

local instance : Fintype (normal F lengths) := Fintype.ofFinite _

def linearThetaFunctional : space ℂ n (∑ s, lengths s) →ₗ[ℂ] ℂ :=
  coefficientFunctional h hb (Nat.card F) n (∑ s, lengths s) hdn
    (Nat.card (normal F lengths) : ℂ)⁻¹ (fun u : normal F lengths => (theta F lengths p u⁻¹ : ℂ))
    (linearNormalPartition F lengths L hJordan hn)

theorem linearThetaFunctional_schur
    (hp : ∀ s, 0 < lengths s)
    (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
    (hm : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)
    (lam : PartitionOf (∑ s, lengths s)) :
    linearThetaFunctional F lengths L hJordan hn p h hb n hdn
      (FiniteSchurHomogeneityR3.schurVector ℂ n (∑ s, lengths s)
        ((allEquiv n (∑ s, lengths s) hdn).symm lam)) =
      ((eta F lengths p).degree : ℂ) *
        ((HallLittlewoodSchurTriangularityR3.evaluatedCoefficient h hb (Nat.card F : ℤ)
          ((partitionEquiv (∑ s, lengths s)).symm (partitionTranspose lam))
          ((partitionEquiv (∑ s, lengths s)).symm (partition lengths hp)) : ℤ) : ℂ) := by
  rw [linearThetaFunctional, coefficientFunctional_schur h hb _ _ _ _ _ _ _ hs]
  exact linear_theta_average F lengths L hJordan hn hp p h hb hs hdual hGL hm lam

end Linear

section Unitary
open CenteredUnitaryThetaRadicalR3 CenteredUnitaryHeisenbergR3 CenteredFactorPartitionR6
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ)
  (L : Type) [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (e : K →ₐ[F] L)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hn : 0 < ∑ s, lengths s) (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (n : ℕ) (hdn : (∑ s, lengths s) ≤ n)

local instance : Fintype (normal F K hquad lengths) := Fintype.ofFinite _

def unitaryThetaFunctional : space ℂ n (∑ s, lengths s) →ₗ[ℂ] ℂ :=
  coefficientFunctional h hb (-(Nat.card F : ℚ)) n (∑ s, lengths s) hdn
    (Nat.card (normal F K hquad lengths) : ℂ)⁻¹
    (fun u : normal F K hquad lengths => (theta F K hquad lengths p u⁻¹ : ℂ))
    (unitaryNormalPartition F K hquad lengths L e hJordan hn)

theorem unitaryThetaFunctional_schur_signed
    (hp : ∀ s, 0 < lengths s)
    (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
    (hm : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)
    (lam : PartitionOf (∑ s, lengths s)) :
    (((-1 : ℚ)^((∑ s, lengths s)/2 + FiniteGreenAlphabetR3.partitionStatistic lam.val.transpose) : ℚ) : ℂ) *
      unitaryThetaFunctional F K hquad lengths L e hJordan hn p h hb n hdn
        (FiniteSchurHomogeneityR3.schurVector ℂ n (∑ s, lengths s)
          ((allEquiv n (∑ s, lengths s) hdn).symm lam)) =
      ((eta F K hquad lengths p).degree : ℂ) *
        ((StaircaseSchurCoefficientR3.signedTransposeCoefficient h hb (Nat.card F : ℤ)
          lam (partition lengths hp) : ℤ) : ℂ) := by
  rw [unitaryThetaFunctional, coefficientFunctional_scaled_schur h hb _ _ _ _ _ _ _ hs]
  exact unitary_theta_average_signed F K hquad lengths L e hJordan hn hp p h hb hs hdual hGU hm lam

end Unitary
end Feit.CenteredThetaCoefficientFunctionalR6
