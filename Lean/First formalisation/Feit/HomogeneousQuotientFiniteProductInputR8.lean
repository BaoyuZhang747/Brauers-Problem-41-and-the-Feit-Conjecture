import Feit.HomogeneousQuotientFiniteProductR8

/-! PROPOSED, UNAPPROVED old finite-product quotient consequence.
Definition only: no inhabitant or consumer is provided. The sole assertion
is that the independently constructed canonical quotient-to-product map is
an isomorphism. Milne5.7,5.10--12,5.20--25 give this by the common fat coset
subfunctor; existing global descent is not silently made relative.
Exact source/type/strict review and root registration remain necessary. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
namespace Feit.HomogeneousQuotientFiniteProductInputR8
open AlgebraicHomogeneousQuotientStatementR8
variable (k : Type) [Field k]

/-- Universal finite-family product comparison, restricted to the same
finite-type affine ambient-group scope as the registered quotient input. -/
def Statement : Prop :=
  ∀ (J : Type) (hfinite : Fintype J),
  letI := hfinite
  ∀ (G H : J → Grp (Over (Spec (CommRingCat.of k)))) (i : ∀j,H j ⟶ G j),
  (∀j,LocallyOfFiniteType (G j).X.hom) →
  (∀j,QuasiCompact (G j).X.hom) →
  (∀j,IsAffine (G j).X.left) →
  (∀j,LocallyOfFiniteType (H j).X.hom) →
  (∀j,QuasiCompact (H j).X.hom) →
  (∀j,IsClosedImmersion (i j).hom.hom.left) →
  ∀ (Q : ∀j,QuotientData k (G j) (H j) (i j))
    (P : QuotientData k (∏ᶜ G) (∏ᶜ H)
      (HomogeneousQuotientFiniteProductR8.inclusion k J G H i)),
  IsIso (HomogeneousQuotientFiniteProductR8.comparison k J G H i Q P)

end Feit.HomogeneousQuotientFiniteProductInputR8
