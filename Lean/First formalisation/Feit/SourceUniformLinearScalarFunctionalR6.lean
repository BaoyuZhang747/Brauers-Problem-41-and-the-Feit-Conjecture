import Feit.SourceUniformLinearTensorEvaluationR6
import Feit.SourceUniformExtractedCoefficientR6

/-! The genuine shifted GL functional of a homogeneous uniform formal
numerator is the actual etaH degree times the original orbit-scalar product.
The chosen and remaining coordinates are evaluated by the proved tensor,
omega, one-letter and allocation identities. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformLinearScalarFunctionalR6
open SourceUniformWeightEquivalenceR6 SourceUniformAllocationShapesR6
open CenteredUnipotentCharacterValuesR2 CenteredLinearFormalTensorR6
open CenteredLinearPolynomialCoordinatesR6 TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open StaircaseYoungDiagramsR2 FiniteScalarFrobeniusOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (k a : ℕ) (hk : 0<k) (ha : 0<a) (ha2 : 2≤a)
  (hn : 1≤dimension (uniformLengths k a))
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : Fˣ) (hx : x≠1)
  {O : Type*} [Fintype O] [DecidableEq O] (w : O→ℕ) (c : O→ℂ)
  (hw : (∑o,w o)=k) (hwpos : ∀o,0<w o)
  (hsize : OrdinaryUniformTorusLabelR6.rank k a≤dimension (uniformLengths k a))

local notation "ll" => uniformLengths k a
local notation "ss" => shortest a ha
local notation "nn" => dimension ll
local notation "ee" => boolEquiv k a hk ha ha2
local notation "ww" => linearDegree F L (n:=nn)
local notation "jj" => alphabets F L ll ss hn x ee
local notation "hjj" => alphabets_injective F L ll ss hn x hx ee
local notation "hwj" => alphabet_degree F L ll ss hn x ee
local notation "P" => formalProduct ℂ nn w c (fun _ => staircase a)
local notation "eps" => (fun (_ : Bool) (i : Fin nn) => (-1:ℂ)^i.val)

variable (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
    (@CommRing.toCommSemiring ℂ Complex.commRing)
    (Bool × Fin (CenteredLinearPolynomialCoordinatesR6.dimension (uniformLengths k a))) _
    (fun i => i.2.val+1)
    (formalProduct ℂ (CenteredLinearPolynomialCoordinatesR6.dimension (uniformLengths k a))
      w c (fun _ => staircase a))
    (CenteredLinearPolynomialCoordinatesR6.dimension (uniformLengths k a)))
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hmult : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)

include hw hwpos hsize homega hmon hs hdual hGL hmult in
theorem formalProduct_functional :
    CenteredScalarGreenFunctionalR6.coefficientFunctional F ll ss p x L hJordan h hb
      (numeratorVector ℂ nn nn eps ww nn jj hjj hwj P hP) =
      ((CenteredScalarCentralizerHeisenbergR6.etaH F ll ss p x hx).degree : ℂ) * ∏o,c o := by
  rw [SourceUniformLinearTensorEvaluationR6.numerator_remaining_coordinate F L k a hk ha ha2
    hn hJordan x hx nn P hP h hb ht homega hmon p hs hdual hGL hmult]
  exact congrArg (fun z : ℂ =>
    ((CenteredScalarCentralizerHeisenbergR6.etaH F ll ss p x hx).degree : ℂ)*z)
    (SourceUniformExtractedCoefficientR6.coefficientVector_coordinate w k a nn hk ha2 hw hsize
      (ee false) (by simp) c hP
      (SourceUniformLinearTensorSelectionR6.remaining_total F L k a hk ha ha2 hn hJordan x hx)
      hdual h hb ht homega hmon hwpos (Nat.card F))

end Feit.SourceUniformLinearScalarFunctionalR6
