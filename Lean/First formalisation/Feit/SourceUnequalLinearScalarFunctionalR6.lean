import Feit.SourceUnequalLinearTensorEvaluationR6
import Feit.SourceUnequalExtractedCoefficientR6

/-! The genuine shifted GL functional of the original unequal-support
formal numerator is etaH degree times the larger-label scalar product.
The original source label and actual remaining fiber are retained. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalLinearScalarFunctionalR6
open SourceUnequalWeightEquivalenceR6 SourceUniformAllocationShapesR6
open CenteredLinearFormalTensorR6 CenteredLinearPolynomialCoordinatesR6
open TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteSourceTwoColourTorusR6 OrdinaryUniformRootCosetR6
open StaircaseYoungDiagramsR2 FiniteDualSupportAdamsR6 SourceUnequalDualSupportR6
open FiniteScalarFrobeniusOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p] [Algebra (ZMod p) F]
  (ψ : SourceFiniteFieldConventionR5.Convention L p)
  (φ : MulAut Lˣ) (Q : ℤ) (hφ : ∀x,φ x=x^Q) (hQ : (Q:L)=0)
  (k : ℕ) [NeZero k] (h2kp : (2*k).Coprime p)
  (lam : Lˣ) (hstable : Stable φ k lam) (a b : ℕ) (ha : 0<a) (hbpos : 0<b)
  [Finite (fixedTorus φ (rank k a b).factorial)]
  (hab : b<a)
  (hn : 1≤dimension (OrdinaryUnequalLengthsR6.lengths k a b))
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : Fˣ) (hx : x≠1)
  (hsize : rank k a b≤dimension (OrdinaryUnequalLengthsR6.lengths k a b))

local notation "N" => rank k a b
local notation "ξ" => dualLabel F L p ψ φ Q hφ hQ k h2kp lam hstable a b ha hbpos
local notation "O" => FiniteDualSupportAdamsR6.Support φ (Nat.factorial N) N ξ
local notation "w" => supportDegree φ (Nat.factorial N) N ξ
local notation "ll" => OrdinaryUnequalLengthsR6.lengths k a b
local notation "ss" => shortest a ha
local notation "nn" => dimension ll
local notation "ee" => boolEquiv k a b (NeZero.pos k) hbpos hab
local notation "ww" => linearDegree F L (n:=nn)
local notation "jj" => alphabets F L ll ss hn x ee
local notation "hjj" => alphabets_injective F L ll ss hn x hx ee
local notation "hwj" => alphabet_degree F L ll ss hn x ee
local notation "eps" => (fun (_ : Bool) (i : Fin nn) => (-1:ℂ)^i.val)

include hsize hab hn in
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
    (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hB hJordan)
    (hmult : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hB hJordan) :
    CenteredScalarGreenFunctionalR6.coefficientFunctional F ll ss p x L hJordan h hB
      (numeratorVector ℂ nn nn eps ww nn jj hjj hwj
        (formalProduct ℂ nn w c (fun o => (ξ).val o.val)) hP) =
      ((CenteredScalarCentralizerHeisenbergR6.etaH F ll ss p x hx).degree : ℂ) *
        ∏o,c o ^ (if (ξ).val o.val=staircase a then 1 else 0) := by
  rw [SourceUnequalLinearTensorEvaluationR6.numerator_remaining_coordinate F L k a b
    (NeZero.pos k) hbpos hab hn hJordan x hx nn _ hP h hB ht homega hmon p hs hdual hGL hmult]
  exact congrArg (fun z : ℂ =>
    ((CenteredScalarCentralizerHeisenbergR6.etaH F ll ss p x hx).degree : ℂ)*z)
    (SourceUnequalExtractedCoefficientR6.coefficientVector_coordinate F L p ψ φ Q hφ hQ k
      h2kp lam hstable a b ha hbpos hab nn hsize (ee false) (by simp) h hB ht homega hmon c hP
      (SourceUnequalLinearTensorSelectionR6.remaining_total F L k a b (NeZero.pos k)
        hbpos hab hn hJordan x hx) hdual (Nat.card F))

end Feit.SourceUnequalLinearScalarFunctionalR6
