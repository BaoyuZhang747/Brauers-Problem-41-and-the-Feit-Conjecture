import Feit.HallLittlewoodAlphabetStabilityR6

/-! Coordinates in different finite alphabets agree after literal zero-variable
specialization, in the stable range d <= m <= n. The unique polynomial basis
and its exact published zero-adjoining input are explicit. This module derives
the coordinate comparison; no coefficient comparison is a literature input.
Any application must still prove the displayed specialization of its actual
polynomial. No character or eta-functional identity is asserted here. -/

noncomputable section
open scoped BigOperators
namespace Feit.HallLittlewoodStableCoordinatesR6
open MvPolynomial FiniteHomogeneousSymmetricR3 PartitionShapeEquivalenceR3
open HallLittlewoodAlphabetStabilityR6

def shapeEquiv (m n d : ℕ) (hm : d ≤ m) (hn : d ≤ n) : Shapes n d ≃ Shapes m d :=
  (allEquiv n d hn).trans (allEquiv m d hm).symm

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hs : ZeroAdjoiningInput h)
  {R : Type*} [CommRing R] (f : HallLittlewoodFractionR3.Coeff →+* R)
  (m n d : ℕ) (hmn : m ≤ n) (hdm : d ≤ m)

include hs in
theorem zeroTruncate_basis (mu : Shapes n d) :
    zeroTruncate R m n ((SpecializedHallLittlewoodBasisR3.basis h hb f n d mu).val) =
      (SpecializedHallLittlewoodBasisR3.basis h hb f m d
        (shapeEquiv m n d hdm (hdm.trans hmn) mu)).val := by
  rw [SpecializedHallLittlewoodBasisR3.basis_apply,
    SpecializedHallLittlewoodBasisR3.basis_apply,
    SpecializedHallLittlewoodBasisR3.vector_val,
    SpecializedHallLittlewoodBasisR3.vector_val]
  let part := allEquiv n d (hdm.trans hmn) mu
  have hp : part.val.colLen 0 ≤ m :=
    (colLen_le_card part.val 0).trans (part.property.le.trans hdm)
  have hbig : ofBounded ⟨part, hp.trans hmn⟩ = mu := ofBounded_toBounded mu
  have he := specialized_polynomial_stable R h hs f m n d hmn part hp
  rw [hbig] at he
  exact he

include hs in
/-- Actual basis coefficients agree whenever the actual polynomials are
related by setting the surplus variables to zero. -/
theorem coefficients_zeroTruncate
    (p : space R n d) (q : space R m d)
    (hpq : zeroTruncate R m n p.val = q.val) (mu : Shapes n d) :
    (SpecializedHallLittlewoodBasisR3.basis h hb f n d).repr p mu =
      (SpecializedHallLittlewoodBasisR3.basis h hb f m d).repr q
        (shapeEquiv m n d hdm (hdm.trans hmn) mu) := by
  let e := shapeEquiv m n d hdm (hdm.trans hmn)
  let Bn := SpecializedHallLittlewoodBasisR3.basis h hb f n d
  let Bm := SpecializedHallLittlewoodBasisR3.basis h hb f m d
  have he := congrArg (fun v : space R n d => zeroTruncate R m n v.val)
    (Bn.sum_repr p)
  simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul,
    map_sum, map_mul, zeroTruncate_C] at he
  simp only [Bn, zeroTruncate_basis h hb hs f m n d hmn hdm] at he
  rw [hpq] at he
  have hq : (∑ b : Shapes m d, (Bn.repr p (e.symm b)) • Bm b) = q := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, MvPolynomial.smul_eq_C_mul]
    rw [← e.sum_comp (fun b => MvPolynomial.C (Bn.repr p (e.symm b)) * (Bm b).val)]
    simpa only [Equiv.symm_apply_apply] using he
  have hc := congrArg (fun v : space R m d => Bm.repr v (e mu)) hq
  have hc' : (∑ c : Shapes m d, (Finsupp.single c (Bn.repr p (e.symm c))) (e mu)) =
      Bm.repr q (e mu) := by
    simpa [map_sum, map_smul, Module.Basis.repr_self, Finsupp.sum_apply,
      Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] using hc
  rw [Finset.sum_eq_single (e mu)] at hc'
  · simpa only [Finsupp.single_eq_same, Equiv.symm_apply_apply] using hc'
  · intro c _ hc
    exact Finsupp.single_eq_of_ne hc.symm
  · simp

end Feit.HallLittlewoodStableCoordinatesR6
