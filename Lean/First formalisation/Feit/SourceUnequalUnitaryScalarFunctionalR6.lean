import Feit.SourceUnequalUnitaryTensorEvaluationR6
import Feit.SourceUnequalExtractedCoefficientR6

/-! The genuine shifted GU functional of the original unequal-support
formal numerator is etaH degree times the literal fiber signs and the
larger-label scalar product. No sign cancellation is assumed. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalUnitaryScalarFunctionalR6
open SourceUnequalWeightEquivalenceR6 SourceUniformAllocationShapesR6
open CenteredUnitaryFormalTensorR6 CenteredUnitaryPolynomialCoordinatesR6
open TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open StaircaseYoungDiagramsR2 FiniteDualSupportAdamsR6 SourceUnequalDualSupportR6
open FiniteScalarFrobeniusOrbitsR3 CenteredUnitaryScalarCentralizerR3
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open CenteredThetaPolynomialProductR6

variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (ι : K →ₐ[F] L)
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0<a) (hbpos : 0<b)
  [Finite (fixedTorus φ (rank k a b).factorial)]
  (hab : b<a)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : normOneUnits F K hquad) (hx : x≠1)
  (hsize : rank k a b≤dimension (OrdinaryUnequalLengthsR6.lengths k a b))

local notation "N" => rank k a b
local notation "ξ" => dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hbpos
local notation "O" => FiniteDualSupportAdamsR6.Support φ (Nat.factorial N) N ξ
local notation "w" => supportDegree φ (Nat.factorial N) N ξ
local notation "ll" => OrdinaryUnequalLengthsR6.lengths k a b
local notation "ss" => shortest a ha
local notation "hp" => positive k a b (NeZero.pos k)
local notation "nn" => dimension ll
local notation "ee" => boolEquiv k a b (NeZero.pos k) hbpos hab
local notation "ww" => unitaryDegree F L (n:=nn)
local notation "jj" => alphabets F K hquad L ι ll ss hp x ee
local notation "hjj" => alphabets_injective F K hquad L ι ll ss hp x hx ee
local notation "hwj" => alphabet_degree F K hquad L ι ll ss hp x ee
local notation "eps" => (fun (_ : Bool) (i : Fin nn) => (-1:ℂ)^i.val)
local notation "signs" => (∏ z : Weight (color ll ss), (-1:ℂ)^(fiberDegree ll ss z/2 +
  StaircaseSchurCoefficientR3.statistic (CenteredFactorPartitionR6.fiberPartition ll hp ss z)))

include hsize hab in
theorem formalProduct_functional (c : O→ℂ)
    (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
      (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin nn) _
      (fun i => i.2.val+1) (formalProduct ℂ nn w c (fun o => (ξ).val o.val)) nn)
    (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
    (hB : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
    (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
    (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hB ht)
    (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
    (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
    (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
    (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hB hJordan)
    (hmult : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hB hJordan) :
    CenteredUnitaryGreenFunctionalR6.coefficientFunctional F K hquad ll ss p x hp L ι hJordan h hB
      (numeratorVector ℂ nn nn eps ww nn jj hjj hwj
        (formalProduct ℂ nn w c (fun o => (ξ).val o.val)) hP) =
      ((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad ll ss p x hx).degree : ℂ) * signs *
        ∏o,c o ^ (if (ξ).val o.val=staircase a then 1 else 0) := by
  rw [SourceUnequalUnitaryTensorEvaluationR6.numerator_remaining_coordinate F K hquad L ι k a b
    (NeZero.pos k) hbpos hab hJordan x hx nn _ hP h hB ht homega hmon p hs hdual hGU hmult]
  exact congrArg (fun z : ℂ =>
    ((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad ll ss p x hx).degree : ℂ)*signs*z)
    (SourceUnequalExtractedCoefficientR6.coefficientVector_coordinate F L p ψ φ Q hφ hQ k
      h2kp lam hstable a b ha hbpos hab nn hsize (ee false) (by simp) h hB ht homega hmon c hP
      (SourceUnequalUnitaryTensorSelectionR6.remaining_total F K hquad L ι k a b (NeZero.pos k)
        hbpos hab hJordan x hx) hdual (-(Nat.card F : ℤ)))

end Feit.SourceUnequalUnitaryScalarFunctionalR6
