import Feit.CenteredLinearFormalTensorR6

/-! Exact original shifted GL theta-functional evaluation of a full formal
two-alphabet numerator.  The actual pattern selection and all finite sums
are derived from the constructed tensor expansion; local factors are
evaluated by the already proved genuine etaH tensor identity. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 800000
namespace Feit.CenteredLinearNumeratorFunctionalR6
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3 CenteredScalarCentralizerPairR6
open CenteredLinearPolynomialCoordinatesR6 CenteredScalarProductCoordinatesR6.Linear
open CenteredThetaPolynomialProductR6 CenteredLinearFormalTensorR6
open TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open FiniteScalarFrobeniusOrbitsR3 MultialphabetPatternProjectionR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  {S : Type} [Fintype S] [DecidableEq S] (lengths : S → ℕ) (s₀ : S)
  (hn : 1 ≤ dimension lengths)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : Fˣ) (hx : x ≠ 1) (e : Bool ≃ Weight (color lengths s₀))
  (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
  (hP : P.IsWeightedHomogeneous (fun i => i.2.val+1) (dimension lengths))
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hp : ∀ s, 0 < lengths s)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hmult : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)

local notation "nn" => dimension lengths
local notation "ww" => linearDegree F L (n := dimension lengths)
local notation "jj" => alphabets F L lengths s₀ hn x e
local notation "hjj" => alphabets_injective F L lengths s₀ hn x hx e
local notation "hwj" => alphabet_degree F L lengths s₀ hn x e
local notation "eps" => (fun (_ : Bool) (i : Fin D) => (-1 : ℂ)^i.val)
local notation "ii" => shiftedIndex F L lengths s₀ hJordan x (1 : productNormal F lengths s₀).val
local notation "phi" => CenteredScalarGreenFunctionalR6.coefficientFunctional F lengths s₀ p x L hJordan h hb

include hs hdual hGL hmult in
theorem numerator_functional :
    phi (numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP) =
      ((CenteredScalarCentralizerHeisenbergR6.etaH F lengths s₀ p x hx).degree : ℂ) *
        ∑ m : Support ℂ D P,
          if hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1 then
            MvPolynomial.coeff m.val P *
              ∏ b, CenteredThetaFunctionalComparisonR6.transposeCoefficient h hb ht (Nat.card F)
                nn (fiberDegree lengths s₀ b) (fiber_degree_le F L lengths s₀ hn hJordan x hx 1 b)
                (CenteredFactorPartitionR6.fiberPartition lengths hp s₀ b)
                (selectedFactors F L lengths s₀ hn hJordan x hx e D P hP m hm b)
          else 0 := by
  have he := CenteredScalarPatternProjectionR6.Linear.coefficientFunctional_component
    F L lengths s₀ hn hJordan x hx p h hb (numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP)
  change phi (select ℂ ww nn nn ii.1 (numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP)) =
    phi (numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP) at he
  rw [← he, select_numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP
    (fun o => (linearDegree_bounds F L o).1), map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_smul]
  by_cases hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1
  · rw [if_pos hm, dif_pos hm]
    rw [selected_term F L lengths s₀ hn hJordan x hx e D P hP p h hb hp ht hs hdual hGL hmult m hm]
    simp only [smul_eq_mul]
    ring
  · simp only [if_neg hm, dif_neg hm, map_zero, smul_zero, mul_zero]

end Feit.CenteredLinearNumeratorFunctionalR6
