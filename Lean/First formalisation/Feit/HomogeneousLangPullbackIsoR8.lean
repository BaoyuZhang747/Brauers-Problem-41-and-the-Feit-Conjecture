import Feit.HomogeneousLangDiagramActionR8
import Feit.OverPullbacksR8

/-! The literal scheme Lang fiber product is canonically isomorphic, over
the same base, to the categorical pullback of its orbit and graph maps.
Both projections are retained as actual morphism equalities. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangPullbackIsoR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G} {j : J ⟶ G}
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (F : G ⟶ G) (s : H ⟶ J) (hs : i ≫ F = s ≫ j)
variable {Z : Over (Spec (CommRingCat.of k))} (orbit : Z ⟶ Q.quotient ⨯ R.quotient)

def toPullback : locus k Q R F s hs orbit ⟶ pullback orbit (graphMap k Q R F s hs) :=
  pullback.lift (toOrbit k Q R F s hs orbit) (toQuotient k Q R F s hs orbit)
    (square k Q R F s hs orbit)

def fromPullback : pullback orbit (graphMap k Q R F s hs) ⟶ locus k Q R F s hs orbit :=
  lift k Q R F s hs orbit _ (pullback.fst orbit (graphMap k Q R F s hs))
    (pullback.snd orbit (graphMap k Q R F s hs)) pullback.condition

theorem toPullback_first : toPullback k Q R F s hs orbit ≫
    pullback.fst orbit (graphMap k Q R F s hs) = toOrbit k Q R F s hs orbit :=
  pullback.lift_fst _ _ _

theorem toPullback_second : toPullback k Q R F s hs orbit ≫
    pullback.snd orbit (graphMap k Q R F s hs) = toQuotient k Q R F s hs orbit :=
  pullback.lift_snd _ _ _

theorem fromPullback_first : fromPullback k Q R F s hs orbit ≫ toOrbit k Q R F s hs orbit =
    pullback.fst orbit (graphMap k Q R F s hs) :=
  lift_toOrbit k Q R F s hs orbit _ _ _ _

theorem fromPullback_second : fromPullback k Q R F s hs orbit ≫ toQuotient k Q R F s hs orbit =
    pullback.snd orbit (graphMap k Q R F s hs) :=
  lift_toQuotient k Q R F s hs orbit _ _ _ _

def comparison : locus k Q R F s hs orbit ≅ pullback orbit (graphMap k Q R F s hs) where
  hom := toPullback k Q R F s hs orbit
  inv := fromPullback k Q R F s hs orbit
  hom_inv_id := by
    apply HomogeneousLangDiagramActionR8.hom_ext k Q R F s hs orbit
    · rw [Category.assoc,fromPullback_first,toPullback_first,Category.id_comp]
    · rw [Category.assoc,fromPullback_second,toPullback_second,Category.id_comp]
  inv_hom_id := by
    apply pullback.hom_ext
    · rw [Category.assoc,toPullback_first,fromPullback_first,Category.id_comp]
    · rw [Category.assoc,toPullback_second,fromPullback_second,Category.id_comp]

theorem comparison_first : (comparison k Q R F s hs orbit).hom ≫
    pullback.fst orbit (graphMap k Q R F s hs) = toOrbit k Q R F s hs orbit :=
  toPullback_first k Q R F s hs orbit

theorem comparison_second : (comparison k Q R F s hs orbit).hom ≫
    pullback.snd orbit (graphMap k Q R F s hs) = toQuotient k Q R F s hs orbit :=
  toPullback_second k Q R F s hs orbit

end Feit.HomogeneousLangPullbackIsoR8
