import Feit.GroupSchemeIntersectionCovarianceR8
import Feit.HomogeneousQuotientAutomorphismNaturalityR8
import Feit.HomogeneousQuotientOrbitTranslationR8
import Feit.HomogeneousLangDiagramActionR8

/-! Ambient group-scheme automorphisms preserving both actual subgroups
and commuting with the actual endomorphism act on the literal Lang fiber
product. Intersection, quotient and graph compatibilities are constructed.
Concrete source actions must supply genuine scheme maps and their squares;
no equality detected merely on rational points is used. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangAutomorphismActionR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
universe u
variable (k : Type u) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
  (GroupSchemeIntersectionR8.inclusion k i j))
variable (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
variable (ho : W.quotientMap ≫ orbit = prod.lift Q.quotientMap R.quotientMap)
variable (F : G ⟶ G) (u : H ⟶ J) (hu : i ≫ F = u ≫ j)
variable {B : Type*} [Group B] (a : B →* CategoryTheory.Aut G)
variable (s : B → CategoryTheory.Aut H) (t : B → CategoryTheory.Aut J)
variable (hs : ∀ x, i ≫ (a x).hom = (s x).hom ≫ i)
variable (ht : ∀ x, j ≫ (a x).hom = (t x).hom ≫ j)
variable (haF : ∀ x, (a x).hom ≫ F = F ≫ (a x).hom)

def quotientAction : B →* CategoryTheory.Aut Q.quotient :=
  HomogeneousQuotientAutomorphismsR8.action k Q a s hs

def targetAction : B →* CategoryTheory.Aut R.quotient :=
  HomogeneousQuotientAutomorphismsR8.action k R a t ht

def intersectionAction : B →* CategoryTheory.Aut W.quotient :=
  HomogeneousQuotientAutomorphismsR8.action k W a
    (fun x => GroupSchemeIntersectionCovarianceR8.automorphism k i j (a x) (s x) (t x) (hs x) (ht x))
    (fun x => GroupSchemeIntersectionCovarianceR8.automorphism_square k i j (a x) (s x) (t x) (hs x) (ht x))

def productAction : B →* CategoryTheory.Aut (Q.quotient ⨯ R.quotient) :=
  HomogeneousQuotientOrbitTranslationR8.productAction k Q R
    (quotientAction k i Q a s hs) (targetAction k j R a t ht)

include ho in
theorem orbit_square (x : B) :
    (intersectionAction k i j W a s t hs ht x).hom ≫ orbit =
      orbit ≫ (productAction k i j Q R a s t hs ht x).hom :=
  HomogeneousQuotientAutomorphismNaturalityR8.orbit_square k Q R W orbit ho
    (a x) (s x) (t x)
    (GroupSchemeIntersectionCovarianceR8.automorphism k i j (a x) (s x) (t x) (hs x) (ht x))
    (hs x) (ht x)
    (GroupSchemeIntersectionCovarianceR8.automorphism_square k i j (a x) (s x) (t x) (hs x) (ht x))

include haF in
theorem graph_square (x : B) :
    (quotientAction k i Q a s hs x).hom ≫ graphMap k Q R F u hu =
      graphMap k Q R F u hu ≫ (productAction k i j Q R a s t hs ht x).hom := by
  change _ = _ ≫ prod.map
    (HomogeneousQuotientAutomorphismsR8.quotientIso k Q Q (a x) (s x) (hs x)).hom
    (HomogeneousQuotientAutomorphismsR8.quotientIso k R R (a x) (t x) (ht x)).hom
  simp only [graphMap,prod.comp_lift,prod.lift_map,Category.comp_id,Category.id_comp]
  congr 1
  change (HomogeneousQuotientAutomorphismsR8.quotientIso k Q Q (a x) (s x) (hs x)).hom ≫
      HomogeneousQuotientDescentR8.inducedMap k Q R F u hu =
    HomogeneousQuotientDescentR8.inducedMap k Q R F u hu ≫
      (HomogeneousQuotientAutomorphismsR8.quotientIso k R R (a x) (t x) (ht x)).hom
  exact HomogeneousQuotientAutomorphismNaturalityR8.natural k Q R F u hu
    (a x) (a x) (s x) (t x) (hs x) (ht x) (haF x)

def action : B →* CategoryTheory.Aut (locus k Q R F u hu orbit) :=
  HomogeneousLangDiagramActionR8.action k Q R F u hu orbit
    (quotientAction k i Q a s hs) (intersectionAction k i j W a s t hs ht)
    (productAction k i j Q R a s t hs ht)
    (graph_square k i j Q R F u hu a s t hs ht haF)
    (orbit_square k i j Q R W orbit ho a s t hs ht)

theorem action_toQuotient (x : B) :
    (action k i j Q R W orbit ho F u hu a s t hs ht haF x).hom ≫
      toQuotient k Q R F u hu orbit =
    toQuotient k Q R F u hu orbit ≫ (quotientAction k i Q a s hs x).hom :=
  HomogeneousLangDiagramActionR8.action_toQuotient k Q R F u hu orbit
    (quotientAction k i Q a s hs) (intersectionAction k i j W a s t hs ht)
    (productAction k i j Q R a s t hs ht)
    (graph_square k i j Q R F u hu a s t hs ht haF)
    (orbit_square k i j Q R W orbit ho a s t hs ht) x

theorem action_on_lift (x : B) (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R F u hu orbit) (g : T ⟶ G.X)
    (hy : y ≫ toQuotient k Q R F u hu orbit = g ≫ Q.quotientMap) :
    (y ≫ (action k i j Q R W orbit ho F u hu a s t hs ht haF x).hom) ≫
      toQuotient k Q R F u hu orbit =
      (g ≫ (a x).hom.hom.hom) ≫ Q.quotientMap := by
  rw [Category.assoc,action_toQuotient,←Category.assoc,hy]
  exact HomogeneousQuotientAutomorphismsR8.action_point k Q a s hs x T g

end Feit.HomogeneousLangAutomorphismActionR8
