import Feit.HomogeneousQuotientFiniteProductInputR8

/-! The exact canonical product-quotient isomorphism from the registered
old finite-product consequence. Registration: resume8-finite-product-input-
registration.json,1666cc51. Every geometric source hypothesis remains
explicit. No inhabitant of the old statement is introduced. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientFiniteProductIsoR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientFiniteProductR8
variable (k D : Type) [Field k] [Fintype D]
variable (G H : D → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G d)
variable (hft : ∀d,LocallyOfFiniteType (G d).X.hom)
variable (hqc : ∀d,QuasiCompact (G d).X.hom)
variable (haff : ∀d,IsAffine (G d).X.left)
variable (hHft : ∀d,LocallyOfFiniteType (H d).X.hom)
variable (hHqc : ∀d,QuasiCompact (H d).X.hom)
variable (hi : ∀d,IsClosedImmersion (i d).hom.hom.left)
variable (Q : ∀d,QuotientData k (G d) (H d) (i d))
variable (P : QuotientData k (∏ᶜ G) (∏ᶜ H) (inclusion k D G H i))
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)

def productIso : P.quotient ≅ ∏ᶜ (fun d=>(Q d).quotient) := by
  letI := hProduct D inferInstance G H i hft hqc haff hHft hHqc hi Q P
  exact asIso (comparison k D G H i Q P)

theorem productIso_hom :
    (productIso k D G H i hft hqc haff hHft hHqc hi Q P hProduct).hom=
      comparison k D G H i Q P := rfl

theorem productIso_square :
    P.quotientMap ≫ (productIso k D G H i hft hqc haff hHft hHqc hi Q P hProduct).hom=
      Pi.lift (fun d=>(Pi.π G d).hom.hom ≫ (Q d).quotientMap) :=
  comparison_square k D G H i Q P

theorem productIso_inv_square :
    Pi.lift (fun d=>(Pi.π G d).hom.hom ≫ (Q d).quotientMap) ≫
      (productIso k D G H i hft hqc haff hHft hHqc hi Q P hProduct).inv=P.quotientMap := by
  rw [←productIso_square k D G H i hft hqc haff hHft hHqc hi Q P hProduct,
    Category.assoc,Iso.hom_inv_id,Category.comp_id]

end Feit.HomogeneousQuotientFiniteProductIsoR8
