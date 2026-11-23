import Feit.HomogeneousLangGeometryR8

/-! The identity cosets give an actual base-field point of the canonical
homogeneous Lang fiber product. This proves nonemptiness of that SAME
scheme; no dimension, reducedness or cohomology statement is assumed. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangIdentityR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientOrbitR8 HomogeneousLangFiberR8

variable (k : Type) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable (hi : IsClosedImmersion i.hom.hom.left) (hj : IsClosedImmersion j.hom.hom.left)
variable (hft : LocallyOfFiniteType G.X.hom) (hqc : QuasiCompact G.X.hom)
variable (haff : IsAffine G.X.left) (hQuotient : Statement k)
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (F : G ⟶ G) (s : H ⟶ J) (hs : i ≫ F = s ≫ j)

def identityPoint : base k ⟶ locus k Q R F s hs
    (canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R) :=
  lift k Q R F s hs _ (base k)
    ((1 : base k ⟶ G.X) ≫
      (intersectionQuotient k i j hi hj hft hqc haff hQuotient).quotientMap)
    ((1 : base k ⟶ G.X) ≫ Q.quotientMap) (by
      rw [Category.assoc, canonicalOrbit_square, Category.assoc, graphMap_quotient]
      simp only [prod.comp_lift, ← Category.assoc, MonObj.one_comp])

theorem identityPoint_toQuotient :
    identityPoint k i j hi hj hft hqc haff hQuotient Q R F s hs ≫
      toQuotient k Q R F s hs
        (canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R) =
      (1 : base k ⟶ G.X) ≫ Q.quotientMap :=
  lift_toQuotient _ _ _ _ _ _ _ _ _ _ _

theorem nonempty_locus : Nonempty (locus k Q R F s hs
    (canonicalOrbit k i j hi hj hft hqc haff hQuotient Q R)).left := by
  exact ⟨(identityPoint k i j hi hj hft hqc haff hQuotient Q R F s hs).left
    (Classical.choice (inferInstance : Nonempty (PrimeSpectrum k)))⟩

end Feit.HomogeneousLangIdentityR8
