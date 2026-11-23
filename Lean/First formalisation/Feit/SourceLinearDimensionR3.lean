import Feit.SourceLinearGraphCharactersR3

/-! The source descending staircase with a>=2 has at least three literal
matrix coordinates. This discharges the dimension condition of standard
linear automorphism generation without a separate rank assumption. -/

namespace Feit.SourceLinearDimensionR3
open CenteredJordanSumR2 CenteredUnipotentCharacterValuesR2

variable (a : ℕ) (ha : 2 ≤ a)

def threeCoordinates : Fin 3 → Index (uniformLengths 1 a) :=
  ![⟨⟨0, by omega⟩, ⟨0, by simp only [uniformLengths, one_mul]; omega⟩⟩,
    ⟨⟨0, by omega⟩, ⟨1, by simp only [uniformLengths, one_mul]; omega⟩⟩,
    ⟨⟨1, by omega⟩, ⟨0, by simp only [uniformLengths, one_mul]; omega⟩⟩]

theorem threeCoordinates_injective : Function.Injective (threeCoordinates a ha) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [threeCoordinates]

include ha in
theorem three_le_card : 3 ≤ Fintype.card (Index (uniformLengths 1 a)) := by
  have h := Fintype.card_le_of_injective (threeCoordinates a ha) (threeCoordinates_injective a ha)
  simpa only [Fintype.card_fin] using h

end Feit.SourceLinearDimensionR3
