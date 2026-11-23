import Feit.HomogeneousQuotientSemidirectActionR8
import Feit.HomogeneousLangAutomorphismActionR8

/-! The literal affine action of N semidirect B on the full Lang pullback.
The two diagram squares are derived from actual rational fixed points,
ambient group-scheme commutation, subgroup squares and point covariance.
The resulting action is not an additional geometric input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangSemidirectActionR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousLangFiberR8 HomogeneousQuotientDescentR8
variable (k : Type) [Field k]
variable {G H J : Grp (Over (Spec (CommRingCat.of k)))} (i : H ⟶ G) (j : J ⟶ G)
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
variable (W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
  (GroupSchemeIntersectionR8.inclusion k i j))
variable (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
variable (ho : W.quotientMap ≫ orbit=prod.lift Q.quotientMap R.quotientMap)
variable (F : G ⟶ G) (u : H ⟶ J) (hu : i ≫ F=u ≫ j)
variable {N B : Type} [Group N] [Group B]
variable (a : N →* (base k ⟶ G.X)) (c : B →* Aut G)
variable (s : B → Aut H) (t : B → Aut J)
variable (hs : ∀b,i ≫ (c b).hom=(s b).hom ≫ i)
variable (ht : ∀b,j ≫ (c b).hom=(t b).hom ≫ j)
variable (phi : B →* MulAut N)
variable (hcov : ∀b n,a n ≫ (c b).hom.hom.hom=a (phi b n))
variable (haF : ∀n,a n ≫ F.hom.hom=a n)
variable (hcF : ∀b,(c b).hom ≫ F=F ≫ (c b).hom)

def affineMap (x : N ⋊[phi] B) : G.X ⟶ G.X :=
  (c x.right).hom.hom.hom ≫ SchemeGroupTranslationsR8.translate k G (a x.left) 1

theorem quotient_fac (x : N ⋊[phi] B) :
    Q.quotientMap ≫ (HomogeneousQuotientSemidirectActionR8.action k Q a c s hs phi hcov x).hom =
      affineMap k a c phi x ≫ Q.quotientMap := by
  have hp := HomogeneousQuotientSemidirectActionR8.action_point k Q a c s hs phi hcov x G.X (𝟙 G.X)
  simpa only [Category.id_comp,affineMap,Category.assoc,
    ←Category.assoc,SchemeGroupTranslationsR8.translate_point,
    MonObj.comp_one,inv_one,mul_one,AlgebraicSchemeOrbitMapR8.baseMap_natural_assoc] using hp

include haF hcF in
theorem affine_commutes (x : N ⋊[phi] B) :
    affineMap k a c phi x ≫ F.hom.hom=F.hom.hom ≫ affineMap k a c phi x := by
  have hf := GroupSchemeTranslationNaturalityR8.fixed k F (a x.left) 1
    (haF x.left) (MonObj.one_comp _)
  have hc := congrArg (fun f : G ⟶ G=>f.hom.hom) (hcF x.right)
  change (c x.right).hom.hom.hom ≫ F.hom.hom=F.hom.hom ≫ (c x.right).hom.hom.hom at hc
  simp only [affineMap,Category.assoc]
  rw [hf,←Category.assoc,hc,Category.assoc]

include haF hcF in
theorem quotient_natural (x : N ⋊[phi] B) :
    (HomogeneousQuotientSemidirectActionR8.action k Q a c s hs phi hcov x).hom ≫
      inducedMap k Q R F u hu = inducedMap k Q R F u hu ≫
        (HomogeneousQuotientSemidirectActionR8.action k R a c t ht phi hcov x).hom := by
  apply hom_ext k Q R.quotient
  rw [←Category.assoc,quotient_fac k i Q a c s hs phi hcov x,Category.assoc,inducedMap_fac k Q R F u hu,
    ←Category.assoc,affine_commutes k F a c phi haF hcF x,Category.assoc,
    ←quotient_fac k j R a c t ht phi hcov x,←Category.assoc,
    ←inducedMap_fac k Q R F u hu,Category.assoc]

def quotientAction : N ⋊[phi] B →* Aut Q.quotient :=
  HomogeneousQuotientSemidirectActionR8.action k Q a c s hs phi hcov

def targetAction : N ⋊[phi] B →* Aut R.quotient :=
  HomogeneousQuotientSemidirectActionR8.action k R a c t ht phi hcov

def intersectionAction : N ⋊[phi] B →* Aut W.quotient :=
  HomogeneousQuotientSemidirectActionR8.action k W a c
    (fun b=>GroupSchemeIntersectionCovarianceR8.automorphism k i j (c b) (s b) (t b) (hs b) (ht b))
    (fun b=>GroupSchemeIntersectionCovarianceR8.automorphism_square k i j (c b) (s b) (t b) (hs b) (ht b))
    phi hcov

def productAction : N ⋊[phi] B →* Aut (Q.quotient ⨯ R.quotient) :=
  HomogeneousQuotientOrbitTranslationR8.productAction k Q R
    (quotientAction k i Q a c s hs phi hcov) (targetAction k j R a c t ht phi hcov)

include ho in
theorem orbit_square (x : N ⋊[phi] B) :
    (intersectionAction k i j W a c s t hs ht phi hcov x).hom ≫ orbit =
      orbit ≫ (productAction k i j Q R a c s t hs ht phi hcov x).hom := by
  apply hom_ext k W (Q.quotient ⨯ R.quotient)
  have hw := quotient_fac k (GroupSchemeIntersectionR8.inclusion k i j) W a c
    (fun b=>GroupSchemeIntersectionCovarianceR8.automorphism k i j (c b) (s b) (t b) (hs b) (ht b))
    (fun b=>GroupSchemeIntersectionCovarianceR8.automorphism_square k i j (c b) (s b) (t b) (hs b) (ht b))
    phi hcov x
  change W.quotientMap ≫ (intersectionAction k i j W a c s t hs ht phi hcov x).hom =
    affineMap k a c phi x ≫ W.quotientMap at hw
  rw [←Category.assoc,hw,Category.assoc,ho,←Category.assoc,ho]
  change affineMap k a c phi x ≫ prod.lift Q.quotientMap R.quotientMap =
    prod.lift Q.quotientMap R.quotientMap ≫ prod.map
      (quotientAction k i Q a c s hs phi hcov x).hom (targetAction k j R a c t ht phi hcov x).hom
  simp only [prod.comp_lift,prod.lift_map]
  congr 1
  · exact (quotient_fac k i Q a c s hs phi hcov x).symm
  · exact (quotient_fac k j R a c t ht phi hcov x).symm

include haF hcF in
theorem graph_square (x : N ⋊[phi] B) :
    (quotientAction k i Q a c s hs phi hcov x).hom ≫ graphMap k Q R F u hu =
      graphMap k Q R F u hu ≫ (productAction k i j Q R a c s t hs ht phi hcov x).hom := by
  change _ = _ ≫ prod.map
    (quotientAction k i Q a c s hs phi hcov x).hom (targetAction k j R a c t ht phi hcov x).hom
  simp only [graphMap,prod.comp_lift,prod.lift_map,Category.comp_id,Category.id_comp]
  congr 1
  exact quotient_natural k i j Q R F u hu a c s t hs ht phi hcov haF hcF x

def action : N ⋊[phi] B →* Aut (locus k Q R F u hu orbit) :=
  HomogeneousLangDiagramActionR8.action k Q R F u hu orbit
    (quotientAction k i Q a c s hs phi hcov) (intersectionAction k i j W a c s t hs ht phi hcov)
    (productAction k i j Q R a c s t hs ht phi hcov)
    (graph_square k i j Q R F u hu a c s t hs ht phi hcov haF hcF)
    (orbit_square k i j Q R W orbit ho a c s t hs ht phi hcov)

theorem action_on_lift (x : N ⋊[phi] B) (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R F u hu orbit) (g : T ⟶ G.X)
    (hy : y ≫ toQuotient k Q R F u hu orbit=g ≫ Q.quotientMap) :
    (y ≫ (action k i j Q R W orbit ho F u hu a c s t hs ht phi hcov haF hcF x).hom) ≫
      toQuotient k Q R F u hu orbit =
      ((baseMap k T ≫ a x.left)*(g ≫ (c x.right).hom.hom.hom)) ≫ Q.quotientMap := by
  have hq := HomogeneousLangDiagramActionR8.action_toQuotient k Q R F u hu orbit
    (quotientAction k i Q a c s hs phi hcov) (intersectionAction k i j W a c s t hs ht phi hcov)
    (productAction k i j Q R a c s t hs ht phi hcov)
    (graph_square k i j Q R F u hu a c s t hs ht phi hcov haF hcF)
    (orbit_square k i j Q R W orbit ho a c s t hs ht phi hcov) x
  change (action k i j Q R W orbit ho F u hu a c s t hs ht phi hcov haF hcF x).hom ≫
    toQuotient k Q R F u hu orbit=toQuotient k Q R F u hu orbit ≫
      (quotientAction k i Q a c s hs phi hcov x).hom at hq
  rw [Category.assoc,hq,←Category.assoc,hy]
  exact HomogeneousQuotientSemidirectActionR8.action_point k Q a c s hs phi hcov x T g

end Feit.HomogeneousLangSemidirectActionR8
