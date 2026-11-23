import Feit.MultialphabetSymmetricCoordinatesR3
import Feit.FiniteGreenNumeratorBoundsR3

/-! The literal finite Green numerator belongs to the proved weighted,
separately symmetric polynomial space. The usual Young-diagram label is
transposed inside the determinant; the positive-unitary-character sign is
included exactly once. No vector or character membership is assumed. -/

noncomputable section
namespace Feit.FiniteGreenNumeratorVectorsR3
open FiniteGreenAlphabetR3 PartitionShapeEquivalenceR3 PartitionJordanStringsR3
open MultialphabetSymmetricCoordinatesR3

variable {O : Type*} [Fintype O] (d : O → ℕ) (n : ℕ)

def linearVector (lam : PartitionOf n) : space ℚ d n n := by
  classical
  exact ⟨usualExpression d n lam.val, by
    rw [mem_space]
    refine ⟨?_, fun e => rename_usualExpression d n e lam.val⟩
    simpa only [card_transpose, lam.property] using usualExpression_weighted d n lam.val⟩

def unitaryVector (lam : PartitionOf n) : space ℚ d n n := by
  classical
  exact ⟨unitaryExpression d n lam.val, by
    rw [mem_space]
    refine ⟨?_, fun e => rename_unitaryExpression d n e lam.val⟩
    simpa only [card_transpose, lam.property] using unitaryExpression_weighted d n lam.val⟩

@[simp] theorem linearVector_val (lam : PartitionOf n) :
    (linearVector d n lam).val = usualExpression d n lam.val := rfl

@[simp] theorem unitaryVector_val (lam : PartitionOf n) :
    (unitaryVector d n lam).val = unitaryExpression d n lam.val := rfl

theorem unitaryVector_eq_smul (lam : PartitionOf n) :
    unitaryVector d n lam =
      (-1 : ℚ) ^ (n / 2 + partitionStatistic lam.val.transpose) • linearVector d n lam := by
  apply Subtype.ext
  rfl

end Feit.FiniteGreenNumeratorVectorsR3
