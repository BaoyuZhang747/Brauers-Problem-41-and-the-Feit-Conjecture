import Feit.CenteredThetaFunctionalComparisonR6
import Feit.SupportedSingleAlphabetR6

/-! Literal degree transports commute with the constructed Schur transpose
and actual Hall--Littlewood coefficient maps. Diagram matching, including
the source covector, transports indices without any new comparison input. -/

noncomputable section
namespace Feit.FiniteSchurTransposeDegreeCastR6
open FiniteHomogeneousSymmetricR3 FiniteSchurTransposeR6
open SupportedSingleAlphabetR6 PartitionShapeEquivalenceR3
open PartitionJordanStringsR3 CenteredThetaFunctionalComparisonR6

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  {R : Type*} [Field R] (n : ℕ) {a b : ℕ} (e : a = b)

theorem schurTranspose_cast (ha : a ≤ n) (hb' : b ≤ n) (p : space R n a) :
    schurTranspose h hb ht R n b hb' (castSpace n e p) =
      castSpace n e (schurTranspose h hb ht R n a ha p) := by
  cases e
  rfl

theorem castShape_eq_of_diagram (hb' : b ≤ n) (nu : Shapes n a) (mu : PartitionOf b)
    (hmu : diagram nu = mu.val) :
    castShape n e nu = (allEquiv n b hb').symm mu := by
  apply (allEquiv n b hb').injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact (castShape_diagram n e nu).trans hmu

theorem coefficients_cast_of_diagram
    (f : HallLittlewoodFractionR3.Coeff →+* R) (hb' : b ≤ n)
    (p : space R n a) (nu : Shapes n a) (mu : PartitionOf b)
    (hmu : diagram nu = mu.val) :
    SpecializedHallLittlewoodBasisR3.coefficients h hb f (castSpace n e p)
      ((allEquiv n b hb').symm mu) =
      SpecializedHallLittlewoodBasisR3.coefficients h hb f p nu := by
  rw [← castShape_eq_of_diagram n e hb' nu mu hmu]
  cases e
  rfl

theorem transposeCoefficient_cast (q : ℤ) (ha : a ≤ n) (hb' : b ≤ n)
    (p : space ℂ n a) (mu : PartitionOf b) :
    transposeCoefficient h hb ht q n b hb' mu (castSpace n e p) =
      SpecializedHallLittlewoodBasisR3.coefficients h hb (integralEvaluation q)
        (schurTranspose h hb ht ℂ n a ha p)
        (castShape n e.symm ((allEquiv n b hb').symm mu)) := by
  change SpecializedHallLittlewoodBasisR3.coefficients h hb (integralEvaluation q)
    (schurTranspose h hb ht ℂ n b hb' (castSpace n e p)) _ = _
  rw [schurTranspose_cast h hb ht n e ha hb', coefficients_cast]

end Feit.FiniteSchurTransposeDegreeCastR6
