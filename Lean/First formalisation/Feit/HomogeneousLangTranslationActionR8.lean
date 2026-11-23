import Feit.GroupSchemeIntersectionNormalizerR8
import Feit.HomogeneousQuotientOrbitTranslationR8
import Feit.HomogeneousQuotientTranslationNaturalityR8
import Feit.HomogeneousLangDiagramActionR8

/-! Actual N times M action on the intersection-orbit Lang fiber product.
The input data are literal rational-point embeddings, their fixedness under
the actual group map, and actual subgroup-conjugation squares. The action
on the scheme intersection and all diagram compatibilities are derived.
Concrete source applications must construct those structural data.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangTranslationActionR8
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

def quotientAction : (N × M) →* CategoryTheory.Aut Q.quotient :=
  HomogeneousQuotientTranslationActionR8.action k Q a b s hs

def targetAction : (N × M) →* CategoryTheory.Aut R.quotient :=
  HomogeneousQuotientTranslationActionR8.action k R a b t ht

def intersectionAction : (N × M) →* CategoryTheory.Aut W.quotient :=
  HomogeneousQuotientTranslationActionR8.action k W a b
    (fun m => GroupSchemeIntersectionNormalizerR8.automorphism k i j (b m) (s m) (t m) (hs m) (ht m))
    (fun m => GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j (b m) (s m) (t m) (hs m) (ht m))

def productAction : (N × M) →* CategoryTheory.Aut (Q.quotient ⨯ R.quotient) :=
  HomogeneousQuotientOrbitTranslationR8.productAction k Q R
    (quotientAction k i Q a b s hs) (targetAction k j R a b t ht)

include ho in
theorem orbit_square (x : N × M) :
    (intersectionAction k i j W a b s t hs ht x).hom ≫ orbit =
      orbit ≫ (productAction k i j Q R a b s t hs ht x).hom :=
  HomogeneousQuotientOrbitTranslationR8.orbit_square k Q R W orbit ho
    (a x.1) (b x.2) (s x.2).hom (t x.2).hom
    (GroupSchemeIntersectionNormalizerR8.automorphism k i j (b x.2) (s x.2) (t x.2) (hs x.2) (ht x.2)).hom
    (hs x.2) (ht x.2)
    (GroupSchemeIntersectionNormalizerR8.automorphism_normalizes k i j (b x.2) (s x.2) (t x.2) (hs x.2) (ht x.2))

include haF hbF in
theorem graph_square (x : N × M) :
    (quotientAction k i Q a b s hs x).hom ≫ graphMap k Q R F u hu =
      graphMap k Q R F u hu ≫ (productAction k i j Q R a b s t hs ht x).hom := by
  change _ = _ ≫ prod.map
    (HomogeneousQuotientTranslationsR8.translate k Q (a x.1) (b x.2) (s x.2).hom (hs x.2))
    (HomogeneousQuotientTranslationsR8.translate k R (a x.1) (b x.2) (t x.2).hom (ht x.2))
  simp only [graphMap,prod.comp_lift,prod.lift_map,Category.comp_id,Category.id_comp]
  congr 1
  change translate k Q (a x.1) (b x.2) (s x.2).hom (hs x.2) ≫
      HomogeneousQuotientDescentR8.inducedMap k Q R F u hu =
    HomogeneousQuotientDescentR8.inducedMap k Q R F u hu ≫
      translate k R (a x.1) (b x.2) (t x.2).hom (ht x.2)
  have htn : Normalizes k (i:=j) (b x.2 ≫ F.hom.hom) (t x.2).hom := by
    rw [hbF x.2]
    exact ht x.2
  simpa only [haF x.1,hbF x.2] using
    HomogeneousQuotientTranslationNaturalityR8.natural k Q R F u hu
      (a x.1) (b x.2) (s x.2).hom (t x.2).hom (hs x.2) htn

def action : (N × M) →* CategoryTheory.Aut (locus k Q R F u hu orbit) :=
  HomogeneousLangDiagramActionR8.action k Q R F u hu orbit
    (quotientAction k i Q a b s hs) (intersectionAction k i j W a b s t hs ht)
    (productAction k i j Q R a b s t hs ht)
    (graph_square k i j Q R F u hu a b s t hs ht haF hbF)
    (orbit_square k i j Q R W orbit ho a b s t hs ht)

theorem action_toQuotient (x : N × M) :
    (action k i j Q R W orbit ho F u hu a b s t hs ht haF hbF x).hom ≫
      toQuotient k Q R F u hu orbit =
      toQuotient k Q R F u hu orbit ≫ (quotientAction k i Q a b s hs x).hom :=
  HomogeneousLangDiagramActionR8.action_toQuotient k Q R F u hu orbit
    (quotientAction k i Q a b s hs) (intersectionAction k i j W a b s t hs ht)
    (productAction k i j Q R a b s t hs ht)
    (graph_square k i j Q R F u hu a b s t hs ht haF hbF)
    (orbit_square k i j Q R W orbit ho a b s t hs ht) x

theorem action_on_lift (n : N) (m : M) (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R F u hu orbit) (g : T ⟶ G.X)
    (hy : y ≫ toQuotient k Q R F u hu orbit = g ≫ Q.quotientMap) :
    (y ≫ (action k i j Q R W orbit ho F u hu a b s t hs ht haF hbF (n,m)).hom) ≫
      toQuotient k Q R F u hu orbit =
      ((baseMap k T ≫ a n) * g * (baseMap k T ≫ b m)⁻¹) ≫ Q.quotientMap := by
  rw [Category.assoc,action_toQuotient,← Category.assoc,hy]
  exact HomogeneousQuotientTranslationActionR8.action_point k Q a b s hs n m T g

end Feit.HomogeneousLangTranslationActionR8
