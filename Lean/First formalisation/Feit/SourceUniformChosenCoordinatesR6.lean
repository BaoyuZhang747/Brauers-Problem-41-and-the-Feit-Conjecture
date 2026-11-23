import Feit.ChosenOneRowFunctionalR6
import Feit.SourceUniformAllocationShapesR6

/-! The actual shortest uniform scalar fiber has the one-row covector (k).
Its theta coefficient is therefore literal one-letter extraction AFTER the
constructed Schur transpose. The fiber dimension and row exponent are proved
from the original strings, rather than supplied as coefficient assumptions. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.SourceUniformChosenCoordinatesR6
open SourceUniformAllocationShapesR6 SourceUniformNilpotentPartitionR6
open CenteredUnipotentCharacterValuesR2 CenteredScalarFiberCoordinatesR5
open CenteredLinearScalarCentralizerR5 WeightedZeroGradeBlocksR3
open PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open SchurMonomialTriangularityInputR6 FiniteHomogeneousSymmetricR3
open CenteredThetaFunctionalComparisonR6

variable (k a : ℕ) (hk : 0<k) (ha : 0<a)
  (b : Weight (color (uniformLengths k a) (shortest a ha))) (hb1 : b.val=1)

include hk hb1 in
theorem actual_degree :
    (∑ s, fiberLengths (uniformLengths k a) (shortest a ha) b s) = k := by
  have hcard := (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
    (fun s => Nat.mul_pos hk (Nat.sub_pos_of_lt s.isLt)) (shortest a ha) b).property
  change (CenteredFactorPartitionR6.shape
    (fiberLengths (uniformLengths k a) (shortest a ha) b)).card = _ at hcard
  rw [chosen_partition k a hk ha b hb1, uniformPartition_card k 1 hk] at hcard
  have hc : (StaircaseYoungDiagramsR2.staircase 1).card=1 := by decide
  change k * (StaircaseYoungDiagramsR2.staircase 1).card = _ at hcard
  simpa only [hc, mul_one] using hcard.symm

include hk hb1 in
theorem actual_rowExponent (n : ℕ) (hn : 0<n)
    (hdn : (∑ s, fiberLengths (uniformLengths k a) (shortest a ha) b s) ≤ n) :
    rowExponent ((allEquiv n _ hdn).symm
      (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
        (fun s => Nat.mul_pos hk (Nat.sub_pos_of_lt s.isLt)) (shortest a ha) b)) =
      Finsupp.single (⟨0,hn⟩ : Fin n)
        (∑ s, fiberLengths (uniformLengths k a) (shortest a ha) b s) := by
  ext i
  simp only [rowExponent_apply, allEquiv_symm_rows]
  change (CenteredFactorPartitionR6.shape
    (fiberLengths (uniformLengths k a) (shortest a ha) b)).rowLen i.val = _
  rw [chosen_partition k a hk ha b hb1, uniformPartition_rowLen]
  by_cases hi : i = ⟨0,hn⟩
  · subst i
    simp [actual_degree k a hk ha b hb1]
  · have hv : 1 ≤ i.val := by
      by_contra h
      apply hi
      apply Fin.ext
      change i.val = 0
      omega
    simp [Finsupp.single_eq_of_ne hi, Nat.sub_eq_zero_of_le hv]

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hmon : SchurMonomialTriangularityInputR6.SchurMonomialTriangularityInput)

include hb1 hmon in
theorem chosen_coefficient_oneLetter (q : ℤ) (n : ℕ) (hn : 0<n)
    (hdn : (∑ s, fiberLengths (uniformLengths k a) (shortest a ha) b s) ≤ n)
    (P : space ℂ n (∑ s, fiberLengths (uniformLengths k a) (shortest a ha) b s)) :
    transposeCoefficient h hb ht q n _ hdn
      (CenteredFactorPartitionR6.fiberPartition (uniformLengths k a)
        (fun s => Nat.mul_pos hk (Nat.sub_pos_of_lt s.isLt)) (shortest a ha) b) P =
      (FiniteOneLetterExtractionR6.oneLetter ℂ (⟨0,hn⟩ : Fin n)
        (FiniteSchurTransposeR6.schurTranspose h hb ht ℂ n _ hdn P).val).coeff k := by
  rw [ChosenOneRowFunctionalR6.transposeCoefficient_eq_oneLetter h hb ht hmon
    q hn hdn P _ (actual_rowExponent k a hk ha b hb1 n hn hdn)]
  exact congrArg (fun t => (FiniteOneLetterExtractionR6.oneLetter ℂ (⟨0,hn⟩ : Fin n)
    (FiniteSchurTransposeR6.schurTranspose h hb ht ℂ n _ hdn P).val).coeff t)
      (actual_degree k a hk ha b hb1)

end Feit.SourceUniformChosenCoordinatesR6
