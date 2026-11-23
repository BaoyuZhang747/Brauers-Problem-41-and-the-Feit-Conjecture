import Feit.HomogeneousQuotientOrbitR8

/-! The full-intersection quotient maps to both homogeneous quotients by
actual scheme descent. For the canonical chosen intersection quotient this
map is precisely the canonical orbit, by its quotient square. This permits
product comparisons without a choice-dependent orbit hypothesis. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientIntersectionMapR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
variable (k : Type) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))}
variable (i : H ⟶ G) (j : J ⟶ G)
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (P : QuotientData k G (pullback i j) (pullback.fst i j ≫ i))

def first : P.quotient ⟶ Q.quotient :=
  inducedMap k P Q (𝟙 G) (pullback.fst i j) (by rw [Category.comp_id])

def second : P.quotient ⟶ R.quotient :=
  inducedMap k P R (𝟙 G) (pullback.snd i j) (by
    rw [Category.comp_id]
    exact pullback.condition)

theorem first_square : P.quotientMap ≫ first k i j Q P=Q.quotientMap := by
  rw [first,inducedMap_fac]
  exact Category.id_comp _

theorem second_square : P.quotientMap ≫ second k i j R P=R.quotientMap := by
  rw [second,inducedMap_fac]
  exact Category.id_comp _

def orbit : P.quotient ⟶ Q.quotient ⨯ R.quotient :=
  prod.lift (first k i j Q P) (second k i j R P)

theorem orbit_square : P.quotientMap ≫ orbit k i j Q R P=
    prod.lift Q.quotientMap R.quotientMap := by
  simp only [orbit,prod.comp_lift,first_square,second_square]

theorem canonicalOrbit_eq
    (hi : IsClosedImmersion i.hom.hom.left) (hj : IsClosedImmersion j.hom.hom.left)
    (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
    (haff : IsAffine G.X.left)
    (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k) :
    HomogeneousQuotientOrbitR8.canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R=
      orbit k i j Q R
        (HomogeneousQuotientOrbitR8.intersectionQuotient k i j hi hj hft hqc haff hQuotient) := by
  apply HomogeneousQuotientDescentR8.hom_ext k
    (HomogeneousQuotientOrbitR8.intersectionQuotient k i j hi hj hft hqc haff hQuotient)
  rw [HomogeneousQuotientOrbitR8.canonicalOrbit_square]
  exact (orbit_square k i j Q R
    (HomogeneousQuotientOrbitR8.intersectionQuotient k i j hi hj hft hqc haff hQuotient)).symm

end Feit.HomogeneousQuotientIntersectionMapR8
