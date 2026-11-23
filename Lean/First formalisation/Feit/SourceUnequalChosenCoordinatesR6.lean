import Feit.ChosenOneRowFunctionalR6
import Feit.SourceUnequalAllocationShapesR6

/-! The actual shortest unequal scalar fiber has degree k and one-row
covector (k). Its theta coefficient is literal one-letter extraction after
the constructed Schur transpose. Source: unequal_staircases.tex 282--289.
Original full row-sum strings are retained; no degree/value assumption. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUnequalChosenCoordinatesR6
open SourceUniformAllocationShapesR6 SourceUniformNilpotentPartitionR6
open CenteredScalarFiberCoordinatesR5 CenteredLinearScalarCentralizerR5
open WeightedZeroGradeBlocksR3 PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open SchurMonomialTriangularityInputR6 FiniteHomogeneousSymmetricR3
open CenteredThetaFunctionalComparisonR6

variable (k a b : ℕ) (hk : 0<k) (ha : 0<a) (hab : b<a)
  (c : Weight (color (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha)))
  (hc1 : c.val=1)

include hk hab hc1 in
theorem actual_degree :
    (∑ s, fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c s) = k := by
  have hcard := (CenteredFactorPartitionR6.fiberPartition (OrdinaryUnequalLengthsR6.lengths k a b)
    (OrdinaryUnequalLengthsR6.lengths_pos k a b hk) (shortest a ha) c).property
  change (CenteredFactorPartitionR6.shape
    (fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c)).card = _ at hcard
  rw [SourceUnequalAllocationShapesR6.chosen_partition k a b hk ha hab c hc1,
    uniformPartition_card k 1 hk] at hcard
  have hcard1 : (StaircaseYoungDiagramsR2.staircase 1).card=1 := by decide
  change k * (StaircaseYoungDiagramsR2.staircase 1).card = _ at hcard
  simpa only [hcard1, mul_one] using hcard.symm

include hk hab hc1 in
theorem actual_rowExponent (n : ℕ) (hn : 0<n)
    (hdn : (∑ s, fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c s) ≤ n) :
    rowExponent ((allEquiv n _ hdn).symm
      (CenteredFactorPartitionR6.fiberPartition (OrdinaryUnequalLengthsR6.lengths k a b)
        (OrdinaryUnequalLengthsR6.lengths_pos k a b hk) (shortest a ha) c)) =
      Finsupp.single (⟨0,hn⟩ : Fin n)
        (∑ s, fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c s) := by
  ext i
  simp only [rowExponent_apply, allEquiv_symm_rows]
  change (CenteredFactorPartitionR6.shape
    (fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c)).rowLen i.val = _
  rw [SourceUnequalAllocationShapesR6.chosen_partition k a b hk ha hab c hc1,
    uniformPartition_rowLen]
  by_cases hi : i = ⟨0,hn⟩
  · subst i
    simp [actual_degree k a b hk ha hab c hc1]
  · have hv : 1 ≤ i.val := by
      by_contra h
      apply hi
      apply Fin.ext
      change i.val = 0
      omega
    simp [Finsupp.single_eq_of_ne hi, Nat.sub_eq_zero_of_le hv]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hbasis : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)

include hab hc1 hmon in
theorem chosen_coefficient_oneLetter (q : ℤ) (n : ℕ) (hn : 0<n)
    (hdn : (∑ s, fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c s) ≤ n)
    (P : space ℂ n (∑ s, fiberLengths (OrdinaryUnequalLengthsR6.lengths k a b) (shortest a ha) c s)) :
    transposeCoefficient h hbasis ht q n _ hdn
      (CenteredFactorPartitionR6.fiberPartition (OrdinaryUnequalLengthsR6.lengths k a b)
        (OrdinaryUnequalLengthsR6.lengths_pos k a b hk) (shortest a ha) c) P =
      (FiniteOneLetterExtractionR6.oneLetter ℂ (⟨0,hn⟩ : Fin n)
        (FiniteSchurTransposeR6.schurTranspose h hbasis ht ℂ n _ hdn P).val).coeff k := by
  rw [ChosenOneRowFunctionalR6.transposeCoefficient_eq_oneLetter h hbasis ht hmon
    q hn hdn P _ (actual_rowExponent k a b hk ha hab c hc1 n hn hdn)]
  exact congrArg (fun t => (FiniteOneLetterExtractionR6.oneLetter ℂ (⟨0,hn⟩ : Fin n)
    (FiniteSchurTransposeR6.schurTranspose h hbasis ht ℂ n _ hdn P).val).coeff t)
      (actual_degree k a b hk ha hab c hc1)

end Feit.SourceUnequalChosenCoordinatesR6
