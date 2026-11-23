import Feit.HomogeneousLangIsomorphismR8
import Feit.GroupSchemeConjugateIntersectionR8
import Feit.HomogeneousQuotientAutomorphismsR8

/-! Conjugating both actual subgroup inclusions and intertwining the ambient
endomorphisms gives an actual homogeneous Lang-scheme isomorphism. The orbit
and graph compatibilities are derived from quotient universal properties and
the full scheme-theoretic intersection; no orbit/graph comparison is assumed. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousConjugateLangR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
open HomogeneousQuotientAutomorphismsR8 HomogeneousLangFiberR8
universe u
variable (k : Type u) [Field k]
variable {G G' H J : Grp (Over (Spec (CommRingCat.of k)))}
  (i : H ⟶ G) (j : J ⟶ G) (a : G ≅ G')
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
  (Q' : QuotientData k G' H (i ≫ a.hom)) (R' : QuotientData k G' J (j ≫ a.hom))

def sourceIso : Q.quotient ≅ Q'.quotient :=
  quotientIso k Q Q' a (Iso.refl _) (by simp only [Iso.refl_hom,Category.id_comp])

def targetIso : R.quotient ≅ R'.quotient :=
  quotientIso k R R' a (Iso.refl _) (by simp only [Iso.refl_hom,Category.id_comp])

def productIso : Q.quotient ⨯ R.quotient ≅ Q'.quotient ⨯ R'.quotient :=
  prod.mapIso (sourceIso k i a Q Q') (targetIso k j a R R')

variable (W : QuotientData k G (GroupSchemeIntersectionR8.group k i j)
  (GroupSchemeIntersectionR8.inclusion k i j))
variable (W' : QuotientData k G'
  (GroupSchemeIntersectionR8.group k (i ≫ a.hom) (j ≫ a.hom))
  (GroupSchemeIntersectionR8.inclusion k (i ≫ a.hom) (j ≫ a.hom)))

def intersectionIso : W.quotient ≅ W'.quotient :=
  quotientIso k W W' a (GroupSchemeConjugateIntersectionR8.iso k i j a)
    (GroupSchemeConjugateIntersectionR8.inclusion_square k i j a)

variable (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
  (orbit' : W'.quotient ⟶ Q'.quotient ⨯ R'.quotient)
  (ho : W.quotientMap ≫ orbit=prod.lift Q.quotientMap R.quotientMap)
  (ho' : W'.quotientMap ≫ orbit'=prod.lift Q'.quotientMap R'.quotientMap)

include ho ho' in
theorem orbit_square : (intersectionIso k i j a W W').hom ≫ orbit'=
    orbit ≫ (productIso k i j a Q R Q' R').hom := by
  apply hom_ext k W (Q'.quotient ⨯ R'.quotient)
  change W.quotientMap ≫ ((quotientIso k W W' a
    (GroupSchemeConjugateIntersectionR8.iso k i j a)
    (GroupSchemeConjugateIntersectionR8.inclusion_square k i j a)).hom ≫ orbit')=
    W.quotientMap ≫ (orbit ≫ prod.map
      (quotientIso k Q Q' a (Iso.refl _) _).hom
      (quotientIso k R R' a (Iso.refl _) _).hom)
  rw [←Category.assoc,quotientIso_square,Category.assoc,ho',
    ←Category.assoc,ho,prod.comp_lift,prod.lift_map,
    quotientIso_square,quotientIso_square]

variable (F : G ⟶ G) (F' : G' ⟶ G') (u : H ⟶ J)
  (hu : i ≫ F=u ≫ j) (hF : a.hom ≫ F'=F ≫ a.hom)

include hu hF in
theorem conjugate_square : (i ≫ a.hom) ≫ F'=u ≫ (j ≫ a.hom) := by
  rw [Category.assoc,hF,←Category.assoc,hu,Category.assoc]

include hF in
theorem graph_square : (sourceIso k i a Q Q').hom ≫
    graphMap k Q' R' F' u (conjugate_square k i j a F F' u hu hF)=
    graphMap k Q R F u hu ≫ (productIso k i j a Q R Q' R').hom := by
  apply hom_ext k Q (Q'.quotient ⨯ R'.quotient)
  change Q.quotientMap ≫ ((quotientIso k Q Q' a (Iso.refl _) _).hom ≫
    graphMap k Q' R' F' u (conjugate_square k i j a F F' u hu hF))=
    Q.quotientMap ≫ (graphMap k Q R F u hu ≫ prod.map
      (quotientIso k Q Q' a (Iso.refl _) _).hom
      (quotientIso k R R' a (Iso.refl _) _).hom)
  rw [←Category.assoc,quotientIso_square,Category.assoc,graphMap_quotient,
    ←Category.assoc,graphMap_quotient,prod.comp_lift,prod.lift_map,
    quotientIso_square,Category.assoc,quotientIso_square]
  congr 1
  have he := congrArg (fun v : G ⟶ G' => v.hom.hom) hF
  simp only [Grp.comp_hom_hom] at he
  rw [←Category.assoc,he,Category.assoc]

def iso : locus k Q R F u hu orbit ≅
    locus k Q' R' F' u (conjugate_square k i j a F F' u hu hF) orbit' :=
  HomogeneousLangIsomorphismR8.iso k Q R F u hu orbit
    Q' R' F' u (conjugate_square k i j a F F' u hu hF) orbit'
    (sourceIso k i a Q Q') (intersectionIso k i j a W W')
    (productIso k i j a Q R Q' R')
    (graph_square k i j a Q R Q' R' F F' u hu hF)
    (orbit_square k i j a Q R Q' R' W W' orbit orbit' ho ho')

theorem iso_toQuotient : (iso k i j a Q R Q' R' W W' orbit orbit' ho ho' F F' u hu hF).hom ≫
    toQuotient k Q' R' F' u (conjugate_square k i j a F F' u hu hF) orbit'=
    toQuotient k Q R F u hu orbit ≫ (sourceIso k i a Q Q').hom :=
  HomogeneousLangIsomorphismR8.iso_toQuotient k Q R F u hu orbit
    Q' R' F' u (conjugate_square k i j a F F' u hu hF) orbit'
    (sourceIso k i a Q Q') (intersectionIso k i j a W W')
    (productIso k i j a Q R Q' R') _ _

theorem iso_toOrbit : (iso k i j a Q R Q' R' W W' orbit orbit' ho ho' F F' u hu hF).hom ≫
    toOrbit k Q' R' F' u (conjugate_square k i j a F F' u hu hF) orbit'=
    toOrbit k Q R F u hu orbit ≫ (intersectionIso k i j a W W').hom :=
  HomogeneousLangIsomorphismR8.iso_toOrbit k Q R F u hu orbit
    Q' R' F' u (conjugate_square k i j a F F' u hu hF) orbit'
    (sourceIso k i a Q Q') (intersectionIso k i j a W W')
    (productIso k i j a Q R Q' R') _ _

theorem iso_on_lift (T : Over (Spec (CommRingCat.of k)))
    (y : T ⟶ locus k Q R F u hu orbit) (g : T ⟶ G.X)
    (hy : y ≫ toQuotient k Q R F u hu orbit=g ≫ Q.quotientMap) :
    (y ≫ (iso k i j a Q R Q' R' W W' orbit orbit' ho ho' F F' u hu hF).hom) ≫
      toQuotient k Q' R' F' u (conjugate_square k i j a F F' u hu hF) orbit'=
      (g ≫ a.hom.hom.hom) ≫ Q'.quotientMap := by
  rw [Category.assoc,iso_toQuotient,←Category.assoc,hy,Category.assoc]
  change g ≫ (Q.quotientMap ≫ (quotientIso k Q Q' a (Iso.refl _) _).hom)=_
  rw [quotientIso_square,←Category.assoc]

end Feit.HomogeneousConjugateLangR8
