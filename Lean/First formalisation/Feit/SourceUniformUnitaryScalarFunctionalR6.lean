import Feit.SourceUniformUnitaryTensorEvaluationR6
import Feit.SourceUniformExtractedCoefficientR6

/-! The genuine shifted GU functional of a homogeneous uniform formal
numerator is the actual etaH degree times the original orbit-scalar product.
The chosen and remaining coordinates are evaluated by the proved tensor,
omega, one-letter and allocation identities. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace Feit.SourceUniformUnitaryScalarFunctionalR6
open SourceUniformWeightEquivalenceR6 SourceUniformAllocationShapesR6
open CenteredUnipotentCharacterValuesR2 CenteredUnitaryFormalTensorR6
open CenteredUnitaryPolynomialCoordinatesR6 TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open StaircaseYoungDiagramsR2 FiniteScalarFrobeniusOrbitsR3

open CenteredUnitaryScalarCentralizerR3 CenteredThetaPolynomialProductR6
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
variable (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  (hquad : Module.finrank F K = 2) (L : Type) [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] (ι : K →ₐ[F] L)
  (k a : ℕ) (hk : 0<k) (ha : 0<a) (ha2 : 2≤a)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : normOneUnits F K hquad) (hx : x≠1)
  {O : Type*} [Fintype O] [DecidableEq O] (w : O→ℕ) (c : O→ℂ)
  (hw : (∑o,w o)=k) (hwpos : ∀o,0<w o)
  (hsize : OrdinaryUniformTorusLabelR6.rank k a≤dimension (uniformLengths k a))

local notation "ll" => uniformLengths k a
local notation "ss" => shortest a ha
local notation "hp" => (positive k a hk)
local notation "nn" => dimension ll
local notation "ee" => boolEquiv k a hk ha ha2
local notation "ww" => unitaryDegree F L (n:=nn)
local notation "jj" => alphabets F K hquad L ι ll ss hp x ee
local notation "hjj" => alphabets_injective F K hquad L ι ll ss hp x hx ee
local notation "hwj" => alphabet_degree F K hquad L ι ll ss hp x ee
local notation "P" => formalProduct ℂ nn w c (fun _ => staircase a)
local notation "signs" => (∏ b : Weight (color ll ss), (-1 : ℂ)^(fiberDegree ll ss b / 2 +
  StaircaseSchurCoefficientR3.statistic (CenteredFactorPartitionR6.fiberPartition ll hp ss b)))
local notation "eps" => (fun (_ : Bool) (i : Fin nn) => (-1:ℂ)^i.val)

variable (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
    (@CommRing.toCommSemiring ℂ Complex.commRing)
    (Bool × Fin (CenteredUnitaryPolynomialCoordinatesR6.dimension (uniformLengths k a))) _
    (fun i => i.2.val+1)
    (formalProduct ℂ (CenteredUnitaryPolynomialCoordinatesR6.dimension (uniformLengths k a))
      w c (fun _ => staircase a))
    (CenteredUnitaryPolynomialCoordinatesR6.dimension (uniformLengths k a)))
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGU : GreenCharacterFormulaInputR3.UnitaryCharacterFormulaInput h hb hJordan)
  (hmult : AllPartitionKostkaMultiplicityInputR3.UnitaryMultiplicityInput h hb hJordan)

include hw hwpos hsize homega hmon hs hdual hGU hmult in
theorem formalProduct_functional :
    CenteredUnitaryGreenFunctionalR6.coefficientFunctional F K hquad ll ss p x hp L ι hJordan h hb
      (numeratorVector ℂ nn nn eps ww nn jj hjj hwj P hP) =
      ((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad ll ss p x hx).degree : ℂ) * signs * ∏o,c o := by
  rw [SourceUniformUnitaryTensorEvaluationR6.numerator_remaining_coordinate F K hquad L ι k a hk ha ha2
    hJordan x hx nn P hP h hb ht homega hmon p hs hdual hGU hmult]
  exact congrArg (fun z : ℂ =>
    ((CenteredUnitaryScalarHeisenbergR6.etaH F K hquad ll ss p x hx).degree : ℂ)*signs*z)
    (SourceUniformExtractedCoefficientR6.coefficientVector_coordinate w k a nn hk ha2 hw hsize
      (ee false) (by simp) c hP
      (SourceUniformUnitaryTensorSelectionR6.remaining_total F K hquad L ι k a hk ha ha2 hJordan x hx)
      hdual h hb ht homega hmon hwpos (-(Nat.card F : ℤ)))

end Feit.SourceUniformUnitaryScalarFunctionalR6
