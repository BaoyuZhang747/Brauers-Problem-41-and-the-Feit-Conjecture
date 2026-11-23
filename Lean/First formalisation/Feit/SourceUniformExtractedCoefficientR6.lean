import Feit.SourceUniformRemainingExtractionR6
import Feit.TwoAlphabetRemainingVectorR6

/-! The actual remaining coordinate of the constructed coefficient vector
is the original scalar product. Polynomial equality with the independently
constructed allocation vector is proved by their literal coefficients. -/

noncomputable section
open scoped BigOperators Classical
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Feit.SourceUniformExtractedCoefficientR6
open SourceUniformRemainingExtractionR6 SourceUniformRemainingCoordinatesR6
open SourceUniformAllocationShapesR6 CenteredUnipotentCharacterValuesR2
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open TwoAlphabetNewtonTensorR6 TwoAlphabetRemainingVectorR6
open CenteredThetaFunctionalComparisonR6 StaircaseYoungDiagramsR2

variable {O : Type*} [Fintype O] [DecidableEq O]
  (w : O → ℕ) (k a n : ℕ) (hk : 0<k) (ha : 2≤a)
  (hw : (∑o,w o)=k) (hsize : OrdinaryUniformTorusLabelR6.rank k a≤n)
  (b : Weight (color (uniformLengths k a) (shortest a (by omega)))) (hb0 : b.val=0)
  (c : O → ℂ)
  (hP : (formalProduct ℂ n w c (fun _ => staircase a)).IsWeightedHomogeneous
    (fun i => i.2.val+1) n)
  (hd : k+(∑t,fiberLengths (uniformLengths k a) (shortest a (by omega)) b t)=n)
  (hdual : FiniteDualJacobiTrudiInputR6.DualJacobiTrudiInput)

include hdual in
theorem coefficientVector_eq_allocation (hwpos : ∀o,0<w o) :
    coefficientVector ℂ n n n k _ (formalProduct ℂ n w c (fun _ => staircase a)) hP hd =
      allocationVector w k a n hk ha hw hsize b hb0 c := by
  apply Subtype.ext
  rw [coefficientVector_val, allocationVector_val w k a n hk ha hw hsize b hb0 hdual hwpos c]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (homega : FiniteSchurOmegaInputR6.PowerSumOmegaInput h hb ht)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)

include hdual homega hmon in
theorem coefficientVector_coordinate (hwpos : ∀o,0<w o) (q : ℤ) :
    transposeCoefficient h hb ht q n _ (actual_degree_le w k a n hk ha hw hsize b hb0)
      (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
        (fun s => Nat.mul_pos hk (Nat.sub_pos_of_lt s.isLt)) (shortest a (by omega)) b)
      (coefficientVector ℂ n n n k _ (formalProduct ℂ n w c (fun _ => staircase a)) hP hd) =
        ∏o,c o := by
  rw [coefficientVector_eq_allocation w k a n hk ha hw hsize b hb0 c hP hd hdual hwpos]
  exact allocationVector_coordinate w k a n hk ha hw hsize b hb0 hdual h hb ht homega hmon hwpos q c

end Feit.SourceUniformExtractedCoefficientR6
