import Feit.GroupSchemeFiniteProductIntersectionR8
import Feit.HomogeneousQuotientSubgroupIsoR8
import Feit.HomogeneousQuotientFiniteProductIsoR8

/-! The actual quotient by the full intersection of product subgroups
is the product of the actual quotients by the factor intersections.
The subgroup isomorphism is constructed, and the exact registered old
finite-product input is used only for the canonical quotient comparison.
The displayed quotient square retains the actual ambient projections. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientIntersectionProductR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientFiniteProductR8
variable (k D : Type) [Field k] [Fintype D]
variable (G H J : D → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G d) (j : ∀d,J d ⟶ G d)
variable (hi : ∀d,IsClosedImmersion (i d).hom.hom.left)
variable (hj : ∀d,IsClosedImmersion (j d).hom.hom.left)
variable (hft : ∀d,LocallyOfFiniteType (G d).X.hom)
variable (hqc : ∀d,QuasiCompact (G d).X.hom)
variable (haff : ∀d,IsAffine (G d).X.left)
variable (Q : ∀d,QuotientData k (G d) (pullback (i d) (j d))
    (pullback.fst (i d) (j d) ≫ i d))
variable (P : QuotientData k (∏ᶜ G)
    (pullback (inclusion k D G H i) (inclusion k D G J j))
    (pullback.fst (inclusion k D G H i) (inclusion k D G J j) ≫ inclusion k D G H i))
variable (S : QuotientData k (∏ᶜ G) (∏ᶜ fun d=>pullback (i d) (j d))
    (inclusion k D G (fun d=>pullback (i d) (j d))
      (fun d=>pullback.fst (i d) (j d) ≫ i d)))
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)

def intersectionIso : P.quotient ≅ ∏ᶜ (fun d=>(Q d).quotient) :=
  HomogeneousQuotientSubgroupIsoR8.quotientIso k P S
    (GroupSchemeFiniteProductIntersectionR8.productIso k D G H J i j)
    (GroupSchemeFiniteProductIntersectionR8.inclusion_square k D G H J i j) ≪≫
  HomogeneousQuotientFiniteProductIsoR8.productIso k D G
    (fun d=>pullback (i d) (j d)) (fun d=>pullback.fst (i d) (j d) ≫ i d)
    hft hqc haff
    (fun d=>GroupSchemeIntersectionR8.locallyOfFiniteType k (i d) (j d) (hi d) (hj d) (hft d))
    (fun d=>GroupSchemeIntersectionR8.quasiCompact k (i d) (j d) (hi d) (hj d) (hqc d))
    (fun d=>GroupSchemeIntersectionR8.inclusion_isClosedImmersion k (i d) (j d) (hi d) (hj d))
    Q S hProduct

theorem intersectionIso_square :
    P.quotientMap ≫ (intersectionIso k D G H J i j hi hj hft hqc haff Q P S hProduct).hom=
      Pi.lift (fun d=>(Pi.π G d).hom.hom ≫ (Q d).quotientMap) := by
  unfold intersectionIso
  rw [Iso.trans_hom,←Category.assoc,
    HomogeneousQuotientSubgroupIsoR8.quotientIso_square]
  exact HomogeneousQuotientFiniteProductIsoR8.productIso_square k D G
    (fun d=>pullback (i d) (j d)) (fun d=>pullback.fst (i d) (j d) ≫ i d)
    hft hqc haff
    (fun d=>GroupSchemeIntersectionR8.locallyOfFiniteType k (i d) (j d) (hi d) (hj d) (hft d))
    (fun d=>GroupSchemeIntersectionR8.quasiCompact k (i d) (j d) (hi d) (hj d) (hqc d))
    (fun d=>GroupSchemeIntersectionR8.inclusion_isClosedImmersion k (i d) (j d) (hi d) (hj d))
    Q S hProduct

theorem intersectionIso_coordinate (d : D) :
    P.quotientMap ≫ (intersectionIso k D G H J i j hi hj hft hqc haff Q P S hProduct).hom ≫
      Pi.π (fun d=>(Q d).quotient) d=(Pi.π G d).hom.hom ≫ (Q d).quotientMap := by
  rw [←Category.assoc,intersectionIso_square,Pi.lift_π]

end Feit.HomogeneousQuotientIntersectionProductR8
