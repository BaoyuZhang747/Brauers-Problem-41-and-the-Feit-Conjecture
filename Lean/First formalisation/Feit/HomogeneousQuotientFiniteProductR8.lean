import Feit.GroupSchemeIntersectionR8
import Feit.HomogeneousQuotientDescentR8
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-! The canonical morphism from the quotient of actual finite product
group schemes to the product of their actual quotients. It is constructed
using the registered quotients' existing descent, with its exact quotient
square. Isomorphism is deliberately not asserted here: product-compatible
quotient descent is a separate published consequence requiring review. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientFiniteProductR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
variable (k J : Type) [Field k] [Fintype J]
variable (G H : J → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀ j,H j ⟶ G j)

def inclusion : (∏ᶜ H) ⟶ (∏ᶜ G) := Pi.lift (fun j=>Pi.π H j ≫ i j)

theorem inclusion_projection (j : J) :
    inclusion k J G H i ≫ Pi.π G j=Pi.π H j ≫ i j := Pi.lift_π _ _

variable (Q : ∀j,QuotientData k (G j) (H j) (i j))
variable (P : QuotientData k (∏ᶜ G) (∏ᶜ H) (inclusion k J G H i))

def projection (j : J) : P.quotient ⟶ (Q j).quotient :=
  inducedMap k P (Q j) (Pi.π G j) (Pi.π H j) (inclusion_projection k J G H i j)

theorem projection_square (j : J) :
    P.quotientMap ≫ projection k J G H i Q P j=
      (Pi.π G j).hom.hom ≫ (Q j).quotientMap :=
  inducedMap_fac k P (Q j) (Pi.π G j) (Pi.π H j) (inclusion_projection k J G H i j)

def comparison : P.quotient ⟶ ∏ᶜ (fun j=>(Q j).quotient) :=
  Pi.lift (projection k J G H i Q P)

theorem comparison_projection (j : J) :
    comparison k J G H i Q P ≫ Pi.π (fun j=>(Q j).quotient) j=
      projection k J G H i Q P j := Pi.lift_π _ _

theorem comparison_square :
    P.quotientMap ≫ comparison k J G H i Q P=
      Pi.lift (fun j=>(Pi.π G j).hom.hom ≫ (Q j).quotientMap) := by
  apply Pi.hom_ext
  intro j
  rw [Category.assoc,comparison_projection,Pi.lift_π,projection_square]

theorem comparison_unique (f : P.quotient ⟶ ∏ᶜ (fun j=>(Q j).quotient))
    (hf : P.quotientMap ≫ f=Pi.lift (fun j=>(Pi.π G j).hom.hom ≫ (Q j).quotientMap)) :
    f=comparison k J G H i Q P :=
  HomogeneousQuotientDescentR8.hom_ext k P _ f (comparison k J G H i Q P)
    (hf.trans (comparison_square k J G H i Q P).symm)

end Feit.HomogeneousQuotientFiniteProductR8
