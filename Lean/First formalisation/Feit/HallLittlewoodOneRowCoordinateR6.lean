import Feit.FiniteSortedPrefixR6
import Feit.HallLittlewoodBoundedCoordinatesR6
import Feit.CenteredThetaFunctionalComparisonR6

/-! The genuine HL coordinate at the one-row partition is the literal
monomial coefficient with the whole degree in the first variable. Every
homogeneous polynomial satisfies the required prefix bound. Applying this
to the actual Schur transpose keeps the distinction from raw evaluation. -/

noncomputable section
open scoped BigOperators Classical
namespace Feit.HallLittlewoodOneRowCoordinateR6
open MvPolynomial FiniteAdamsProductSupportR6 FiniteSortedPrefixR6
open FiniteHomogeneousSymmetricR3 SchurMonomialTriangularityInputR6
open HallLittlewoodBoundedCoordinatesR6 CenteredThetaFunctionalComparisonR6
open PartitionJordanStringsR3 PartitionShapeEquivalenceR3

variable {n d : ℕ}

theorem prefix_le_degree (u : Fin n →₀ ℕ) (k : ℕ) : prefixSum u k ≤ u.degree := by
  rw [prefix_eq_sum_filter, Finsupp.degree_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _)

theorem prefix_single_zero (hn : 0 < n) (d k : ℕ) (hk : 0 < k) :
    prefixSum (Finsupp.single (⟨0,hn⟩ : Fin n) d) k = d := by
  rw [prefix_eq_sum_filter, Finset.sum_eq_single (⟨0,hn⟩ : Fin n)]
  · simp
  · intro i _ hi
    simp [Finsupp.single_apply, Ne.symm hi]
  · intro hi
    exact False.elim (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))

theorem bounded_one_row {R : Type*} [CommSemiring R] (hn : 0 < n)
    (p : MvPolynomial (Fin n) R) (hp : p.IsHomogeneous d) :
    BoundedBy p (Finsupp.single (⟨0,hn⟩ : Fin n) d) := by
  intro u hu k
  have hd : u.degree = d := by
    by_contra he
    exact hu (hp.coeff_eq_zero he)
  by_cases hk : k = 0
  · subst k
    simp [prefixSum]
  · rw [prefix_single_zero hn d k (Nat.pos_of_ne_zero hk)]
    exact (prefix_le_degree u k).trans_eq hd

variable (R : Type*) [CommRing R]
  (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (ht : HallLittlewoodSchurTriangularityR3.SchurTriangularityInput h)
  (hm : SchurMonomialTriangularityInput)

include ht hm in
theorem coefficient_one_row (f : HallLittlewoodFractionR3.Coeff →+* R)
    (hn : 0 < n) (p : space R n d) (mu : Shapes n d)
    (hmu : rowExponent mu = Finsupp.single (⟨0,hn⟩ : Fin n) d) :
    SpecializedHallLittlewoodBasisR3.coefficients h hb f p mu =
      p.val.coeff (Finsupp.single (⟨0,hn⟩ : Fin n) d) := by
  change (SpecializedHallLittlewoodBasisR3.basis h hb f n d).repr p mu = _
  rw [coefficient_top R h hb ht hm f p mu
    (by rw [hmu]; exact bounded_one_row hn p.val p.property.1), hmu]

include ht hm in
theorem transposeCoefficient_one_row (q : ℤ) (hn : 0 < n) (hdn : d ≤ n)
    (p : space ℂ n d) (mu : PartitionOf d)
    (hmu : rowExponent ((allEquiv n d hdn).symm mu) =
      Finsupp.single (⟨0,hn⟩ : Fin n) d) :
    transposeCoefficient h hb ht q n d hdn mu p =
      (FiniteSchurTransposeR6.schurTranspose h hb ht ℂ n d hdn p).val.coeff
        (Finsupp.single (⟨0,hn⟩ : Fin n) d) := by
  exact coefficient_one_row ℂ h hb ht hm (integralEvaluation q) hn
    (FiniteSchurTransposeR6.schurTranspose h hb ht ℂ n d hdn p) _ hmu

end Feit.HallLittlewoodOneRowCoordinateR6
