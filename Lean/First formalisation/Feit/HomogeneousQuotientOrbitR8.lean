import Feit.HomogeneousQuotientProductStabilizerR8
import Feit.HomogeneousQuotientProductGeometryR8
import Feit.ReducedOrbitImmersionInputR8

/-! The actual intersection orbit from the exact registered old input.
Registration: resume8-reduced-orbit-input-registration.json (21b96119).
All group, full stabilizer and quotient geometry is constructed independently;
the sole orbit clause supplies local closedness of its canonical map.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientOrbitR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open AlgebraicSchemeOrbitMapR8 HomogeneousQuotientProductStabilizerR8
open HomogeneousQuotientProductGeometryR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable (hi : IsClosedImmersion i.hom.hom.left) (hj : IsClosedImmersion j.hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left) (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)

def intersectionQuotient : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
    (GroupSchemeIntersectionR8.inclusion k i j) :=
  Classical.choice (intersectionQuotient_nonempty k hi hj hft hqc haff hQuotient)

variable (Q : QuotientData k G H i) (R : QuotientData k G J j)

def canonicalOrbit : (intersectionQuotient k i j hi hj hft hqc haff hQuotient).quotient ⟶
    Q.quotient ⨯ R.quotient :=
  quotientOrbit k (action k Q R) (identityPair k Q R)
    (GroupSchemeIntersectionR8.inclusion_isClosedImmersion k i j hi hj)
    (fullStabilizer k Q R hi hj)
    (intersectionQuotient k i j hi hj hft hqc haff hQuotient)

theorem canonicalOrbit_square :
    (intersectionQuotient k i j hi hj hft hqc haff hQuotient).quotientMap ≫
      canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R =
      prod.lift Q.quotientMap R.quotientMap := by
  exact (quotientOrbit_square k (action k Q R) (identityPair k Q R)
    (GroupSchemeIntersectionR8.inclusion_isClosedImmersion k i j hi hj)
    (fullStabilizer k Q R hi hj)
    (intersectionQuotient k i j hi hj hft hqc haff hQuotient)).trans (orbitMap_eq k Q R)

variable [IsAlgClosed k] (hred : IsReduced G.X.left)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement k)

def presentation : ReducedOrbitImmersionStatementR8.OrbitPresentation k
    (action k Q R) (identityPair k Q R)
    (intersectionQuotient k i j hi hj hft hqc haff hQuotient) :=
  Classical.choice (hOrbit inferInstance G (GroupSchemeIntersectionR8.group k i j)
    (GroupSchemeIntersectionR8.inclusion k i j) (Q.quotient ⨯ R.quotient)
    (action k Q R) (identityPair k Q R)
    hft hqc haff hred
    (GroupSchemeIntersectionR8.locallyOfFiniteType k i j hi hj hft)
    (GroupSchemeIntersectionR8.quasiCompact k i j hi hj hqc)
    (GroupSchemeIntersectionR8.inclusion_isClosedImmersion k i j hi hj)
    (product_locallyOfFiniteType k Q.quotient R.quotient
      Q.quotient_locallyOfFiniteType R.quotient_locallyOfFiniteType)
    (product_quasiCompact k Q.quotient R.quotient Q.quotient_quasiCompact R.quotient_quasiCompact)
    (product_closedDiagonal k Q.quotient R.quotient Q.quotient_closedDiagonal R.quotient_closedDiagonal)
    (fullStabilizer k Q R hi hj)
    (intersectionQuotient k i j hi hj hft hqc haff hQuotient))

theorem presentation_map_eq :
    (presentation k i j hi hj hft hqc haff hQuotient Q R hred hOrbit).immersion =
      canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R :=
  quotientOrbit_unique k (action k Q R) (identityPair k Q R)
    (GroupSchemeIntersectionR8.inclusion_isClosedImmersion k i j hi hj)
    (fullStabilizer k Q R hi hj)
    (intersectionQuotient k i j hi hj hft hqc haff hQuotient)
    (presentation k i j hi hj hft hqc haff hQuotient Q R hred hOrbit).immersion
    (presentation k i j hi hj hft hqc haff hQuotient Q R hred hOrbit).quotient_square

def canonicalFactor : LocallyClosedSchemeFactorR8.Factorization
    (canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R).left := by
  have he := congrArg (fun f => f.left)
    (presentation_map_eq k i j hi hj hft hqc haff hQuotient Q R hred hOrbit)
  exact he ▸ (presentation k i j hi hj hft hqc haff hQuotient Q R hred hOrbit).locallyClosed

end Feit.HomogeneousQuotientOrbitR8
