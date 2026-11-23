import Feit.CenteredUnitaryFormalTensorR6

/-! Exact original shifted GU theta-functional evaluation of a full formal
two-alphabet numerator.  Actual pattern selection and finite-sum linearity
are proved. The original factor signs and negative-q coordinates remain in
the resulting formula. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace Feit.CenteredUnitaryNumeratorFunctionalR6
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3 CenteredUnitaryScalarPairR6
open CenteredUnitaryPolynomialCoordinatesR6 CenteredScalarProductCoordinatesR6.Unitary
open CenteredThetaPolynomialProductR6 CenteredUnitaryFormalTensorR6
open TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open FiniteScalarFrobeniusOrbitsR3 MultialphabetPatternProjectionR6
open CenteredUnitaryScalarCentralizerR3

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (ι : K →ₐ[F] L)
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hp : ∀ s, 0 < lengths s)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : normOneUnits F K hquad) (hx : x ≠ 1) (e : Bool ≃ Weight (color lengths s₀))
  (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
  (hP : P.IsWeightedHomogeneous (fun i => i.2.val+1) (dimension lengths))
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hmult : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)

local notation "nn" => dimension lengths
local notation "ww" => unitaryDegree F L (n := dimension lengths)
local notation "jj" => alphabets F K hquad L ι lengths s₀ hp x e
local notation "hjj" => alphabets_injective F K hquad L ι lengths s₀ hp x hx e
local notation "hwj" => alphabet_degree F K hquad L ι lengths s₀ hp x e
local notation "eps" => (fun (_ : Bool) (i : Fin D) => (-1 : ℂ)^i.val)
local notation "ii" => shiftedIndex F K hquad L ι lengths s₀ hp hJordan x
  (1 : productNormal F K hquad lengths s₀).val
local notation "phi" => CenteredUnitaryGreenFunctionalR6.coefficientFunctional
  F K hquad lengths s₀ p x hp L ι hJordan h hb

include hs hdual hGU hmult in
theorem numerator_functional :
    phi (numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP) =
      ((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad lengths s₀ p x hx).degree : ℂ) *
        (∏ b : Weight (color lengths s₀), (-1 : ℂ)^(fiberDegree lengths s₀ b / 2 +
          StaircaseSchurCoefficientR3.statistic (CenteredFactorPartitionR6.fiberPartition lengths hp s₀ b))) *
        ∑ m : Support ℂ D P,
          if hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1 then
            MvPolynomial.coeff m.val P *
              ∏ b, CenteredThetaFunctionalComparisonR6.transposeCoefficient h hb ht (-(Nat.card F : ℤ))
                nn (fiberDegree lengths s₀ b)
                (fiber_degree_le F K hquad L ι lengths s₀ hp hJordan x hx 1 b)
                (CenteredFactorPartitionR6.fiberPartition lengths hp s₀ b)
                (selectedFactors F K hquad L ι lengths s₀ hp hJordan x hx e D P hP m hm b)
          else 0 := by
  have he := CenteredScalarPatternProjectionR6.Unitary.coefficientFunctional_component
    F K hquad L ι lengths s₀ hp hJordan x hx p h hb
    (numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP)
  change phi (select ℂ ww nn nn ii.1 (numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP)) =
    phi (numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP) at he
  rw [← he, select_numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP
    (fun o => (unitaryDegree_bounds F L o).1), map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_smul]
  by_cases hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1
  · rw [if_pos hm, dif_pos hm]
    rw [selected_term F K hquad L ι lengths s₀ hp hJordan x hx e D P hP
      p h hb ht hs hdual hGU hmult m hm]
    simp only [smul_eq_mul]
    ring
  · simp only [if_neg hm, dif_neg hm, map_zero, smul_zero, mul_zero]

end Feit.CenteredUnitaryNumeratorFunctionalR6
