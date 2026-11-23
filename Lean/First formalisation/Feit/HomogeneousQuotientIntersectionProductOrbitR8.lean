import Feit.HomogeneousQuotientIntersectionMapR8
import Feit.HomogeneousQuotientIntersectionProductR8

/-! The canonical orbit of the full intersection of product subgroups
is the product of the actual factor orbits, under the constructed quotient
comparisons. This is equality of scheme morphisms, proved through the
quotient universal property rather than through geometric points. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientIntersectionProductOrbitR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientFiniteProductR8
open HomogeneousQuotientIntersectionMapR8 HomogeneousQuotientIntersectionProductR8
variable (k D : Type) [Field k] [Fintype D]
variable (G H J : D → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀d,H d ⟶ G d) (j : ∀d,J d ⟶ G d)
variable (hi : ∀d,IsClosedImmersion (i d).hom.hom.left)
variable (hj : ∀d,IsClosedImmersion (j d).hom.hom.left)
variable (hft : ∀d,LocallyOfFiniteType (G d).X.hom)
variable (hqc : ∀d,QuasiCompact (G d).X.hom)
variable (haff : ∀d,IsAffine (G d).X.left)
variable (Q : ∀d,QuotientData k (G d) (H d) (i d))
variable (R : ∀d,QuotientData k (G d) (J d) (j d))
variable (T : ∀d,QuotientData k (G d) (pullback (i d) (j d))
    (pullback.fst (i d) (j d) ≫ i d))
variable (QG : QuotientData k (∏ᶜ G) (∏ᶜ H) (inclusion k D G H i))
variable (RG : QuotientData k (∏ᶜ G) (∏ᶜ J) (inclusion k D G J j))
variable (P : QuotientData k (∏ᶜ G)
    (pullback (inclusion k D G H i) (inclusion k D G J j))
    (pullback.fst (inclusion k D G H i) (inclusion k D G J j) ≫ inclusion k D G H i))
variable (S : QuotientData k (∏ᶜ G) (∏ᶜ fun d=>pullback (i d) (j d))
    (inclusion k D G (fun d=>pullback (i d) (j d))
      (fun d=>pullback.fst (i d) (j d) ≫ i d)))
variable (hProduct : HomogeneousQuotientFiniteProductInputR8.Statement k)

def coordinateOrbit : (∏ᶜ fun d=>(T d).quotient) ⟶
    (∏ᶜ fun d=>(Q d).quotient) ⨯ (∏ᶜ fun d=>(R d).quotient) :=
  prod.lift
    (Pi.lift (fun d=>Pi.π (fun d=>(T d).quotient) d ≫ first k (i d) (j d) (Q d) (T d)))
    (Pi.lift (fun d=>Pi.π (fun d=>(T d).quotient) d ≫ second k (i d) (j d) (R d) (T d)))

theorem comparison_orbit :
    (intersectionIso k D G H J i j hi hj hft hqc haff T P S hProduct).hom ≫
      coordinateOrbit k D G H J i j Q R T =
    orbit k (inclusion k D G H i) (inclusion k D G J j) QG RG P ≫
      prod.map (comparison k D G H i Q QG) (comparison k D G J j R RG) := by
  apply HomogeneousQuotientDescentR8.hom_ext k P
  apply prod.hom_ext
  · apply Pi.hom_ext
    intro d
    simp only [Category.assoc,coordinateOrbit,prod.lift_fst,prod.map_fst,
      Pi.lift_π,orbit,comparison_projection]
    have h := congrArg (fun f=>f ≫ first k (i d) (j d) (Q d) (T d))
      (intersectionIso_coordinate k D G H J i j hi hj hft hqc haff T P S hProduct d)
    have hl : P.quotientMap ≫
        (intersectionIso k D G H J i j hi hj hft hqc haff T P S hProduct).hom ≫
        Pi.π (fun d=>(T d).quotient) d ≫ first k (i d) (j d) (Q d) (T d)=
        (Pi.π G d).hom.hom ≫ (Q d).quotientMap := by
      simpa only [Category.assoc,first_square] using h
    rw [hl]
    simp only [Category.assoc,prod.lift_fst_assoc]
    rw [←Category.assoc,first_square,projection_square]
  · apply Pi.hom_ext
    intro d
    simp only [Category.assoc,coordinateOrbit,prod.lift_snd,prod.map_snd,
      Pi.lift_π,orbit,comparison_projection]
    have h := congrArg (fun f=>f ≫ second k (i d) (j d) (R d) (T d))
      (intersectionIso_coordinate k D G H J i j hi hj hft hqc haff T P S hProduct d)
    have hl : P.quotientMap ≫
        (intersectionIso k D G H J i j hi hj hft hqc haff T P S hProduct).hom ≫
        Pi.π (fun d=>(T d).quotient) d ≫ second k (i d) (j d) (R d) (T d)=
        (Pi.π G d).hom.hom ≫ (R d).quotientMap := by
      simpa only [Category.assoc,second_square] using h
    rw [hl]
    simp only [Category.assoc,prod.lift_snd_assoc]
    rw [←Category.assoc,second_square,projection_square]

end Feit.HomogeneousQuotientIntersectionProductOrbitR8
