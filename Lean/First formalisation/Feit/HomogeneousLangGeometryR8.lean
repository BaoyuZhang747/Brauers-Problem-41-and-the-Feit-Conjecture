import Feit.HomogeneousQuotientOrbitR8
import Feit.HomogeneousLangFiniteTypeR8
import Feit.ClassicalCompactSupportInterfaceR8

/-! The genuine separated finite-type Lang fiber product, using the exact
registered quotient and reduced-orbit inputs. Its locally closed map is
derived from the actual intersection orbit. This constructs geometry only;
no finite-group action or cohomological comparison is supplied as an input.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangGeometryR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientOrbitR8
open HomogeneousLangFiberR8 HomogeneousLangFiniteTypeR8
variable (k : Type) [Field k] [IsAlgClosed k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable (hi : IsClosedImmersion i.hom.hom.left) (hj : IsClosedImmersion j.hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left) (hred : IsReduced G.X.left)
variable (hQuotient : AlgebraicHomogeneousQuotientStatementR8.Statement k)
variable (hOrbit : ReducedOrbitImmersionInputR8.Statement k)
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (F : G ⟶ G) (s : H ⟶ J) (hs : i ≫ F = s ≫ j)

def geometry : ClassicalCompactSupportInterfaceR8.Geometry k where
  obj := locus k Q R F s hs (canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R)
  locallyOfFiniteType := locus_locallyOfFiniteType k Q R F s hs
    (canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R)
    (intersectionQuotient k i j hi hj hft hqc haff hQuotient).quotient_locallyOfFiniteType
  quasiCompact := locus_quasiCompact k Q R F s hs
    (canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R)
    (intersectionQuotient k i j hi hj hft hqc haff hQuotient).quotient_quasiCompact
  closedDiagonal := locus_closedDiagonal k Q R F s hs
    (canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R)
    (canonicalFactor k i j hi hj hft hqc haff hQuotient Q R hred hOrbit)

include hred hOrbit in
theorem locallyClosed_range : IsLocallyClosed (Set.range
    (toQuotient k Q R F s hs
      (canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R)).left) :=
  HomogeneousLangFiberR8.locallyClosed_range k Q R F s hs
    (canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R)
    (canonicalFactor k i j hi hj hft hqc haff hQuotient Q R hred hOrbit)

end Feit.HomogeneousLangGeometryR8
