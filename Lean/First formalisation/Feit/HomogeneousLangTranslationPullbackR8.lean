import Feit.HomogeneousLangPullbackActionR8
import Feit.HomogeneousLangTranslationActionR8

/-! The already constructed N times M translation action is equivariant
with the literal categorical-pullback action under the canonical Lang
comparison. All normalizer and fixed-point data are precisely the existing
translation data; no additional action-comparison hypothesis is supplied. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangTranslationPullbackR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientTranslationsR8 HomogeneousLangFiberR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
  (GroupSchemeIntersectionR8.inclusion k i j))
variable (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
variable (ho : W.quotientMap ≫ orbit = prod.lift Q.quotientMap R.quotientMap)
variable (F : G ⟶ G) (u : H ⟶ J) (hu : i ≫ F = u ≫ j)
variable {N M : Type*} [Group N] [Group M]
variable (a : N →* (base k ⟶ G.X)) (b : M →* (base k ⟶ G.X))
variable (s : M → CategoryTheory.Aut H) (t : M → CategoryTheory.Aut J)
variable (hs : ∀ m, Normalizes k (i:=i) (b m) (s m).hom)
variable (ht : ∀ m, Normalizes k (i:=j) (b m) (t m).hom)
variable (haF : ∀ n, a n ≫ F.hom.hom = a n) (hbF : ∀ m, b m ≫ F.hom.hom = b m)

def action : (N × M) →* CategoryTheory.Aut (pullback orbit (graphMap k Q R F u hu)) :=
  HomogeneousLangPullbackActionR8.action k Q R F u hu orbit
    (HomogeneousLangTranslationActionR8.quotientAction k i Q a b s hs)
    (HomogeneousLangTranslationActionR8.intersectionAction k i j W a b s t hs ht)
    (HomogeneousLangTranslationActionR8.productAction k i j Q R a b s t hs ht)
    (HomogeneousLangTranslationActionR8.graph_square k i j Q R F u hu a b s t hs ht haF hbF)
    (HomogeneousLangTranslationActionR8.orbit_square k i j Q R W orbit ho a b s t hs ht)

theorem equivariant (x : N × M) :
    (HomogeneousLangTranslationActionR8.action k i j Q R W orbit ho F u hu
      a b s t hs ht haF hbF x).hom ≫ (HomogeneousLangPullbackIsoR8.comparison k Q R F u hu orbit).hom =
    (HomogeneousLangPullbackIsoR8.comparison k Q R F u hu orbit).hom ≫
      (action k i j Q R W orbit ho F u hu a b s t hs ht haF hbF x).hom :=
  HomogeneousLangPullbackActionR8.action_equivariant k Q R F u hu orbit
    (HomogeneousLangTranslationActionR8.quotientAction k i Q a b s hs)
    (HomogeneousLangTranslationActionR8.intersectionAction k i j W a b s t hs ht)
    (HomogeneousLangTranslationActionR8.productAction k i j Q R a b s t hs ht)
    (HomogeneousLangTranslationActionR8.graph_square k i j Q R F u hu a b s t hs ht haF hbF)
    (HomogeneousLangTranslationActionR8.orbit_square k i j Q R W orbit ho a b s t hs ht) x

theorem action_on_lift (n : N) (m : M) (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ pullback orbit (graphMap k Q R F u hu)) (g : T ⟶ G.X)
    (hy : y ≫ pullback.snd orbit (graphMap k Q R F u hu) = g ≫ Q.quotientMap) :
    (y ≫ (action k i j Q R W orbit ho F u hu a b s t hs ht haF hbF (n,m)).hom) ≫
      pullback.snd orbit (graphMap k Q R F u hu) =
      ((baseMap k T ≫ a n) * g * (baseMap k T ≫ b m)⁻¹) ≫ Q.quotientMap := by
  change (y ≫ (HomogeneousLangPullbackActionR8.action k Q R F u hu orbit _ _ _ _ _ (n,m)).hom) ≫ _ = _
  rw [Category.assoc,HomogeneousLangPullbackActionR8.action_second,←Category.assoc,hy]
  exact HomogeneousQuotientTranslationActionR8.action_point k Q a b s hs n m T g

end Feit.HomogeneousLangTranslationPullbackR8
