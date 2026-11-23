import Feit.SourceUnequalLinearTensorSelectionR6
import Feit.CenteredLinearNumeratorFunctionalR6
import Feit.TwoAlphabetChosenCoordinateR6

/-! The full unequal GL numerator functional reduces to the genuine
remaining-fiber coordinate after the chosen Schur transpose and one-letter
extraction. Every degree filter and the chosen coefficient one are proved. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
namespace Feit.SourceUnequalLinearTensorEvaluationR6
open SourceUnequalWeightEquivalenceR6 SourceUniformAllocationShapesR6
open SourceUnequalLinearTensorSelectionR6 CenteredUnipotentCharacterValuesR2
open CenteredLinearFormalTensorR6 CenteredLinearPolynomialCoordinatesR6
open CenteredScalarProductCoordinatesR6.Linear
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open CenteredScalarCentralizerPairR6 WeightedZeroGradeBlocksR3
open TwoAlphabetNewtonTensorR6 TwoAlphabetTensorVectorsR6
open TwoAlphabetRemainingVectorR6 CenteredThetaPolynomialProductR6
open SupportedSingleAlphabetR6 CenteredThetaFunctionalComparisonR6
open FiniteScalarFrobeniusOrbitsR3

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (k a c : ℕ) (hk : 0<k) (hc : 0<c) (hca : c<a)
  (hn : 1≤dimension (OrdinaryUnequalLengthsR6.lengths k a c))
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (x : Fˣ) (hx : x≠1)
  (D : ℕ) (P : MvPolynomial (Bool × Fin D) ℂ)
  (hP : @MvPolynomial.IsWeightedHomogeneous ℂ ℕ
    (@CommRing.toCommSemiring ℂ Complex.commRing) (Bool × Fin D) _
    (fun i => i.2.val+1) P (dimension (OrdinaryUnequalLengthsR6.lengths k a c)))
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)

local notation "ll" => OrdinaryUnequalLengthsR6.lengths k a c
local notation "ss" => shortest a (hc.trans hca)
local notation "nn" => dimension ll
local notation "ee" => boolEquiv k a c hk hc hca
local notation "ww" => linearDegree F L (n:=nn)
local notation "jj" => alphabets F L ll ss hn x ee
local notation "hjj" => alphabets_injective F L ll ss hn x hx ee
local notation "hwj" => alphabet_degree F L ll ss hn x ee
local notation "ii" => shiftedIndex F L ll ss hJordan x (1 : productNormal F ll ss).val
local notation "dd" => fiberDegree ll ss (ee false)
local notation "hp" => (OrdinaryUnequalLengthsR6.lengths_pos k a c hk)
local notation "bound" => fiber_degree_le F L ll ss hn hJordan x hx 1
local notation "target" => CenteredFactorPartitionR6.fiberPartition ll hp ss
local notation "factor" => (fun b => transposeCoefficient h hb ht (Nat.card F) nn
  (fiberDegree ll ss b) (bound b) (target b))
local notation "eps" => (fun (_ : Bool) (i : Fin D) => (-1 : ℂ)^i.val)
local notation "total" => remaining_total F L k a c hk hc hca hn hJordan x hx

include homega hmon in
theorem selected_chosen (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) :
    factor (ee true) (selectedFactors F L ll ss hn hJordan x hx ee D P hP m hm (ee true))=1 := by
  have hmdegree := (pattern_iff F L k a c hk hc hca hn hJordan x hx D P hP m).mp hm
  have he : selectedFactors F L ll ss hn hJordan x hx ee D P hP m hm (ee true) =
      castSpace nn (hmdegree.trans (SourceUnequalChosenCoordinatesR6.actual_degree
        k a c hk (hc.trans hca) hca (ee true) (by simp)).symm) (localVector ℂ nn D eps m.val true) := by
    apply Subtype.ext
    rw [selectedFactors_val, castSpace_val]
    rfl
  rw [he]
  exact TwoAlphabetChosenCoordinateR6.castLocalVector_coordinate h hb ht homega
    nn D m.val true _ _ (bound (ee true)) hmon (Nat.card F) hn _
    (SourceUnequalChosenCoordinatesR6.actual_rowExponent k a c hk (hc.trans hca) hca
      (ee true) (by simp) nn hn (bound (ee true)))

include homega hmon in
theorem selected_product (m : Support ℂ D P)
    (hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1) :
    (∏ b, factor b (selectedFactors F L ll ss hn hJordan x hx ee D P hP m hm b)) =
      factor (ee false) (localRemaining ℂ nn D nn k dd P hP total m
        ((pattern_iff F L k a c hk hc hca hn hJordan x hx D P hP m).mp hm)) := by
  rw [← Equiv.prod_comp ee (fun b => factor b
    (selectedFactors F L ll ss hn hJordan x hx ee D P hP m hm b)), Fintype.prod_bool]
  rw [selected_chosen F L k a c hk hc hca hn hJordan x hx D P hP h hb ht homega hmon m hm]
  simp only [one_mul]
  rw [selected_remaining]

variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) F]
  (hs : HallLittlewoodAlphabetStabilityR6.ZeroAdjoiningInput h)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)
  (hGL : GreenCharacterFormulaInputR3.LinearCharacterFormulaInput h hb hJordan)
  (hmult : AllPartitionKostkaMultiplicityInputR3.LinearMultiplicityInput h hb hJordan)

include homega hmon hs hdual hGL hmult in
theorem numerator_remaining_coordinate :
    CenteredScalarGreenFunctionalR6.coefficientFunctional F ll ss p x L hJordan h hb
      (numeratorVector ℂ nn D eps ww nn jj hjj hwj P hP) =
      ((CenteredScalarCentralizerHeisenbergR6.etaH F ll ss p x hx).degree : ℂ) *
        factor (ee false) (coefficientVector ℂ nn D nn k dd P hP total) := by
  rw [CenteredLinearNumeratorFunctionalR6.numerator_functional F L ll ss hn hJordan x hx
    ee D P hP p h hb hp ht hs hdual hGL hmult,
    map_coefficientVector]
  apply congrArg (fun z : ℂ =>
    ((CenteredScalarCentralizerHeisenbergR6.etaH F ll ss p x hx).degree : ℂ)*z)
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : monomialPattern ℂ D ww nn jj hjj hwj P hP m = ii.1
  · have hd := (pattern_iff F L k a c hk hc hca hn hJordan x hx D P hP m).mp hm
    rw [dif_pos hm, dif_pos hd, selected_product F L k a c hk hc hca hn hJordan x hx
      D P hP h hb ht homega hmon m hm]
  · have hd : ¬localDegree D m.val true=k := by
      intro hd
      exact hm ((pattern_iff F L k a c hk hc hca hn hJordan x hx D P hP m).mpr hd)
    rw [dif_neg hm, dif_neg hd]

end Feit.SourceUnequalLinearTensorEvaluationR6
