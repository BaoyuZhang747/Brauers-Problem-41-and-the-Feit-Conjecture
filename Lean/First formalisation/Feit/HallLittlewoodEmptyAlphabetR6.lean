import Feit.HallLittlewoodAlphabetStabilityR6
import Feit.HallLittlewoodBoundaryR3

/-! The zero-variable boundary of literal Hall--Littlewood zero-adjoining.
A partition fitting in no variables is empty and has degree zero. The empty
and one-variable zero-part fraction formulas both equal one; uniqueness of
the normalized integral lift gives the required polynomial identity. No
alphabet-stability or integral-basis hypothesis is used or constructed. -/

noncomputable section
open scoped BigOperators
namespace Feit.HallLittlewoodEmptyAlphabetR6
open FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodBoundaryR3 HallLittlewoodAlphabetStabilityR6

theorem bounded_zero_degree {d : ℕ} (mu : BoundedPartitions 0 d) : d = 0 := by
  simpa using (sum_rows (ofBounded mu)).symm

theorem bounded_zero_diagram {d : ℕ} (mu : BoundedPartitions 0 d) : mu.val.val = ⊥ :=
  size_zero_diagram ⟨mu.val.val, mu.val.property.trans (bounded_zero_degree mu)⟩

variable (h : NormalizationDivisibilityInput)

theorem polynomial_empty {d : ℕ} (mu : Shapes 0 d) : polynomial h mu = 1 := by
  symm
  apply polynomial_unique h mu 1
  simp only [map_one, hallLittlewood_empty]

theorem polynomial_single_zero (mu : Shapes 1 0) : polynomial h mu = 1 := by
  have hr : rows mu 0 = 0 := by simpa using sum_rows mu
  symm
  apply polynomial_unique h mu 1
  simp only [map_one, hallLittlewood_single, hr, pow_zero]

/-- Exactly the n=0 component, including the forced d=0 convention. -/
theorem zero_adjoining_empty {d : ℕ} (mu : BoundedPartitions 0 d) :
    zeroTruncate Coeff 0 1
      (polynomial h (ofBounded ⟨mu.val, mu.property.trans (Nat.le_succ 0)⟩)) =
      polynomial h (ofBounded mu) := by
  have hd := bounded_zero_degree mu
  subst d
  rw [polynomial_single_zero, polynomial_empty, map_one]

/-- Coefficient evaluation of the proved boundary, never a fraction-field
specialization and never an inhabitant of full zero-adjoining stability. -/
theorem specialized_zero_adjoining_empty {R : Type*} [CommRing R]
    (f : Coeff →+* R) {d : ℕ} (mu : BoundedPartitions 0 d) :
    zeroTruncate R 0 1
      (SpecializedHallLittlewoodBasisR3.polynomial h f
        (ofBounded ⟨mu.val, mu.property.trans (Nat.le_succ 0)⟩)) =
      SpecializedHallLittlewoodBasisR3.polynomial h f (ofBounded mu) := by
  have hd := bounded_zero_degree mu
  subst d
  simp only [SpecializedHallLittlewoodBasisR3.polynomial,
    polynomial_single_zero, polynomial_empty, map_one]

end Feit.HallLittlewoodEmptyAlphabetR6
