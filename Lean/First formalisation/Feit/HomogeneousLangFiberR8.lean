import Feit.HomogeneousQuotientDescentR8
import Feit.LocallyClosedSchemeFactorR8

/-! The literal fiber-product geometry underlying a homogeneous Lang locus.
An actual group/subgroup square gives its quotient map. For any actual
orbit morphism, the locus is its ordinary scheme pullback along (id,Fbar).
A supplied geometric locally closed factorization pulls back functorially;
no orbit-immersion Statement or image identification is used here.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangFiberR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G} {j : J ⟶ G}
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (F : G ⟶ G) (s : H ⟶ J) (hs : i ≫ F = s ≫ j)

def graphMap : Q.quotient ⟶ Q.quotient ⨯ R.quotient :=
  prod.lift (𝟙 Q.quotient) (inducedMap k Q R F s hs)

theorem graphMap_quotient : Q.quotientMap ≫ graphMap k Q R F s hs =
    prod.lift Q.quotientMap (F.hom.hom ≫ R.quotientMap) := by
  simp only [graphMap, prod.comp_lift, Category.comp_id, inducedMap_fac]

variable {Z : Over (Spec (CommRingCat.of k))} (orbit : Z ⟶ Q.quotient ⨯ R.quotient)

def locus : Over (Spec (CommRingCat.of k)) :=
  Over.mk (pullback.snd orbit.left (graphMap k Q R F s hs).left ≫ Q.quotient.hom)

def toQuotient : locus k Q R F s hs orbit ⟶ Q.quotient :=
  Over.homMk (pullback.snd orbit.left (graphMap k Q R F s hs).left) rfl

def toOrbit : locus k Q R F s hs orbit ⟶ Z :=
  Over.homMk (pullback.fst orbit.left (graphMap k Q R F s hs).left) (by
    change pullback.fst orbit.left (graphMap k Q R F s hs).left ≫ Z.hom =
      pullback.snd orbit.left (graphMap k Q R F s hs).left ≫ Q.quotient.hom
    rw [← orbit.w, ← Category.assoc, pullback.condition, Category.assoc,
      (graphMap k Q R F s hs).w])

theorem square : toOrbit k Q R F s hs orbit ≫ orbit =
    toQuotient k Q R F s hs orbit ≫ graphMap k Q R F s hs := by
  apply Over.OverMorphism.ext
  exact pullback.condition

def lift (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ Z) (b : T ⟶ Q.quotient)
    (hab : a ≫ orbit = b ≫ graphMap k Q R F s hs) : T ⟶ locus k Q R F s hs orbit :=
  Over.homMk (pullback.lift a.left b.left (congrArg (fun f => f.left) hab)) (by
    change pullback.lift a.left b.left _ ≫
      (pullback.snd orbit.left (graphMap k Q R F s hs).left ≫ Q.quotient.hom) = T.hom
    rw [← Category.assoc, pullback.lift_snd]
    exact b.w)

theorem lift_toOrbit (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ Z)
    (b : T ⟶ Q.quotient) (hab : a ≫ orbit = b ≫ graphMap k Q R F s hs) :
    lift k Q R F s hs orbit T a b hab ≫ toOrbit k Q R F s hs orbit = a := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

theorem lift_toQuotient (T : Over (Spec (CommRingCat.of k))) (a : T ⟶ Z)
    (b : T ⟶ Q.quotient) (hab : a ≫ orbit = b ≫ graphMap k Q R F s hs) :
    lift k Q R F s hs orbit T a b hab ≫ toQuotient k Q R F s hs orbit = b := by
  apply Over.OverMorphism.ext
  exact pullback.lift_snd _ _ _

def locallyClosedFactor (p : LocallyClosedSchemeFactorR8.Factorization orbit.left) :
    LocallyClosedSchemeFactorR8.Factorization (toQuotient k Q R F s hs orbit).left :=
  LocallyClosedSchemeFactorR8.pullbackFactor p (graphMap k Q R F s hs).left

theorem locallyClosed_range (p : LocallyClosedSchemeFactorR8.Factorization orbit.left) :
    IsLocallyClosed (Set.range (toQuotient k Q R F s hs orbit).left) :=
  LocallyClosedSchemeFactorR8.locallyClosed_range (locallyClosedFactor k Q R F s hs orbit p)

end Feit.HomogeneousLangFiberR8
