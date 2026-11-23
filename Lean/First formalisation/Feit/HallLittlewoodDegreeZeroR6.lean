import Feit.HallLittlewoodEmptyAlphabetR6

/-! The actual degree-zero Hall--Littlewood polynomial in every finite
alphabet equals one. Homogeneity makes it constant; existing zero-adjoining
stability and the proved empty-alphabet formula determine that constant.
The same equality is transported through actual coefficient specialization
and the existing integral basis construction. The existing normalization,
zero-adjoining and (only for basis results) integral-basis inputs remain
explicit. No new literature assertion or free polynomial family is supplied. -/

noncomputable section
namespace Feit.HallLittlewoodDegreeZeroR6
open MvPolynomial FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3
open HallLittlewoodFractionR3 HallLittlewoodIntegralBasisInputR3
open HallLittlewoodAlphabetStabilityR6

theorem eq_one_of_zeroTruncate_zero {R : Type*} [CommRing R] {n : ℕ}
    (p : MvPolynomial (Fin n) R) (hp : p.IsHomogeneous 0)
    (ht : zeroTruncate R 0 n p = 1) : p = 1 := by
  have hc : p = MvPolynomial.C (p.coeff 0) :=
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin n)).mpr hp)
  rw [hc, zeroTruncate_C] at ht
  have hcoeff : p.coeff 0 = 1 :=
    MvPolynomial.C_injective (Fin 0) R (by simpa only [map_one] using ht)
  rw [hc, hcoeff, map_one]

variable (h : NormalizationDivisibilityInput) (hs : ZeroAdjoiningInput h)

include hs in
theorem polynomial_degree_zero {n : ℕ} (mu : Shapes n 0) : polynomial h mu = 1 := by
  let nu : PartitionJordanStringsR3.PartitionOf 0 := (toBounded mu).val
  have hz : nu.val.colLen 0 ≤ 0 := (colLen_le_card nu.val 0).trans nu.property.le
  have hshape : ofBounded (⟨nu, hz.trans (Nat.zero_le n)⟩ : BoundedPartitions n 0) = mu :=
    ofBounded_toBounded mu
  apply eq_one_of_zeroTruncate_zero (polynomial h mu) (polynomial_homogeneous h mu)
  have ht := polynomial_stable h hs 0 n 0 (Nat.zero_le n) nu hz
  rw [hshape, HallLittlewoodEmptyAlphabetR6.polynomial_empty] at ht
  exact ht

variable {R : Type*} [CommRing R] (f : Coeff →+* R)

include hs in
theorem specialized_polynomial_degree_zero {n : ℕ} (mu : Shapes n 0) :
    SpecializedHallLittlewoodBasisR3.polynomial h f mu = 1 := by
  rw [SpecializedHallLittlewoodBasisR3.polynomial, polynomial_degree_zero h hs, map_one]

/-- The literal constant polynomial one in the degree-zero symmetric space. -/
def oneVector (R : Type*) [CommRing R] (n : ℕ) : space R n 0 :=
  ⟨1, MvPolynomial.isHomogeneous_one (Fin n) R, MvPolynomial.IsSymmetric.one⟩

@[simp] theorem oneVector_val (R : Type*) [CommRing R] (n : ℕ) :
    (oneVector R n).val = 1 := rfl

variable (hb : IntegralBasisInput h)

include hs in
theorem specialized_basis_val_degree_zero {n : ℕ} (mu : Shapes n 0) :
    (SpecializedHallLittlewoodBasisR3.basis h hb f n 0 mu).val = 1 := by
  rw [SpecializedHallLittlewoodBasisR3.basis_apply,
    SpecializedHallLittlewoodBasisR3.vector_val, specialized_polynomial_degree_zero h hs]

include hs in
theorem specialized_basis_eq_oneVector {n : ℕ} (mu : Shapes n 0) :
    SpecializedHallLittlewoodBasisR3.basis h hb f n 0 mu = oneVector R n := by
  apply Subtype.ext
  exact specialized_basis_val_degree_zero h hs f hb mu

include hs in
/-- Every inactive degree-zero alphabet contributes the actual coordinate one. -/
theorem coefficients_oneVector {n : ℕ} (mu : Shapes n 0) :
    SpecializedHallLittlewoodBasisR3.coefficients h hb f (oneVector R n) mu = 1 := by
  classical
  unfold SpecializedHallLittlewoodBasisR3.coefficients
  rw [← specialized_basis_eq_oneVector h hs f hb mu]
  simp only [Module.Basis.repr_self, Finsupp.single_eq_same]

end Feit.HallLittlewoodDegreeZeroR6
