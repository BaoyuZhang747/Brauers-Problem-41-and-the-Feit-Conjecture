import Feit.HomogeneousQuotientFiniteProductR8

/-! Actual coordinatewise and index-shifted group maps descend to finite
product quotients. Their canonical comparison square is proved by unique
quotient descent. This applies to the forward maps of a skew cyclic word;
no coordinate map is assumed invertible. No product IsIso input is used. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientProductNaturalityR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
open HomogeneousQuotientFiniteProductR8
variable (k J : Type) [Field k] [Fintype J]
variable (G H G' H' : J → Grp (Over (Spec (CommRingCat.of k))))
variable (i : ∀j,H j ⟶ G j) (i' : ∀j,H' j ⟶ G' j)
variable (t : J → J) (F : ∀j,G (t j) ⟶ G' j) (s : ∀j,H (t j) ⟶ H' j)

def groupMap : (∏ᶜ G) ⟶ (∏ᶜ G') := Pi.lift (fun j=>Pi.π G (t j) ≫ F j)

theorem groupMap_projection (j : J) :
    groupMap k J G G' t F ≫ Pi.π G' j=Pi.π G (t j) ≫ F j := Pi.lift_π _ _

variable (hs : ∀j,i (t j) ≫ F j=s j ≫ i' j)

include hs in
theorem inclusion_square :
    inclusion k J G H i ≫ groupMap k J G G' t F=
      groupMap k J H H' t s ≫ inclusion k J G' H' i' := by
  apply Pi.hom_ext
  intro j
  calc
    (inclusion k J G H i ≫ groupMap k J G G' t F) ≫ Pi.π G' j =
        (Pi.π H (t j) ≫ i (t j)) ≫ F j := by
      rw [Category.assoc,groupMap_projection,←Category.assoc,inclusion_projection]
    _ = (Pi.π H (t j) ≫ s j) ≫ i' j := by rw [Category.assoc,hs,←Category.assoc]
    _ = (groupMap k J H H' t s ≫ inclusion k J G' H' i') ≫ Pi.π G' j := by
      symm
      rw [Category.assoc,inclusion_projection,←Category.assoc,groupMap_projection]

variable (Q : ∀j,QuotientData k (G j) (H j) (i j))
variable (R : ∀j,QuotientData k (G' j) (H' j) (i' j))
variable (P : QuotientData k (∏ᶜ G) (∏ᶜ H) (inclusion k J G H i))
variable (P' : QuotientData k (∏ᶜ G') (∏ᶜ H') (inclusion k J G' H' i'))

def quotientMap : P.quotient ⟶ P'.quotient :=
  inducedMap k P P' (groupMap k J G G' t F) (groupMap k J H H' t s)
    (inclusion_square k J G H G' H' i i' t F s hs)

def coordinateMap : (∏ᶜ fun j=>(Q j).quotient) ⟶ ∏ᶜ (fun j=>(R j).quotient) :=
  Pi.lift (fun j=>Pi.π (fun j=>(Q j).quotient) (t j) ≫
    inducedMap k (Q (t j)) (R j) (F j) (s j) (hs j))

theorem coordinateMap_projection (j : J) :
    coordinateMap k J G H G' H' i i' t F s hs Q R ≫ Pi.π (fun j=>(R j).quotient) j=
      Pi.π (fun j=>(Q j).quotient) (t j) ≫
        inducedMap k (Q (t j)) (R j) (F j) (s j) (hs j) := Pi.lift_π _ _

theorem comparison_natural :
    quotientMap k J G H G' H' i i' t F s hs P P' ≫ comparison k J G' H' i' R P'=
      comparison k J G H i Q P ≫ coordinateMap k J G H G' H' i i' t F s hs Q R := by
  apply HomogeneousQuotientDescentR8.hom_ext k P
  apply Pi.hom_ext
  intro j
  have hf : (groupMap k J G G' t F).hom.hom ≫ (Pi.π G' j).hom.hom =
      (Pi.π G (t j)).hom.hom ≫ (F j).hom.hom :=
    congrArg (fun f=>f.hom.hom) (groupMap_projection k J G G' t F j)
  simp only [Category.assoc,comparison_projection,coordinateMap_projection]
  rw [←Category.assoc,←Category.assoc,quotientMap,inducedMap_fac,
    Category.assoc,projection_square,←Category.assoc,hf,Category.assoc]
  have hq : P.quotientMap ≫ (comparison k J G H i Q P ≫
      Pi.π (fun j=>(Q j).quotient) (t j))=
      (Pi.π G (t j)).hom.hom ≫ (Q (t j)).quotientMap := by
    rw [comparison_projection,projection_square]
  have hq' := congrArg (fun f=>f ≫
    inducedMap k (Q (t j)) (R j) (F j) (s j) (hs j)) hq
  simpa only [Category.assoc,inducedMap_fac] using hq'.symm

end Feit.HomogeneousQuotientProductNaturalityR8
