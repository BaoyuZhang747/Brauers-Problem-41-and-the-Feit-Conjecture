import Feit.HomogeneousQuotientTranslationActionR8

/-! Two-sided translations preserve the actual diagonal quotient orbit
diagram. The proof uses the literal quotient-map square and the universal
descent property; it does not detect morphisms by geometric points.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientOrbitTranslationR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientDescentR8 HomogeneousQuotientTranslationsR8
universe u
variable (k : Type u) [Field k]
variable {G H J O : Grp (Over (Spec (CommRingCat.of k)))}
variable {i : H ⟶ G} {j : J ⟶ G} {l : O ⟶ G}
variable (Q : QuotientData k G H i) (R : QuotientData k G J j) (W : QuotientData k G O l)

theorem orbit_square (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ho : W.quotientMap ≫ orbit = prod.lift Q.quotientMap R.quotientMap)
    (a b : base k ⟶ G.X) (s : H ⟶ H) (t : J ⟶ J) (v : O ⟶ O)
    (hs : Normalizes k (i:=i) b s) (ht : Normalizes k (i:=j) b t)
    (hv : Normalizes k (i:=l) b v) :
    translate k W a b v hv ≫ orbit = orbit ≫
      prod.map (translate k Q a b s hs) (translate k R a b t ht) := by
  apply hom_ext k W (Q.quotient ⨯ R.quotient)
  rw [← Category.assoc,translate_fac,Category.assoc,ho,
    ← Category.assoc,ho,prod.comp_lift,prod.lift_map,translate_fac,translate_fac]

def productAction {A : Type*} [Group A]
    (a : A →* CategoryTheory.Aut Q.quotient) (b : A →* CategoryTheory.Aut R.quotient) :
    A →* CategoryTheory.Aut (Q.quotient ⨯ R.quotient) where
  toFun t := prod.mapIso (a t) (b t)
  map_one' := by
    apply CategoryTheory.Aut.ext
    simp only [map_one,prod.mapIso_hom]
    exact prod.map_id_id
  map_mul' x y := by
    apply CategoryTheory.Aut.ext
    change prod.map (a (x*y)).hom (b (x*y)).hom =
      prod.map (a y).hom (b y).hom ≫ prod.map (a x).hom (b x).hom
    rw [map_mul,map_mul]
    change prod.map ((a y).hom ≫ (a x).hom) ((b y).hom ≫ (b x).hom) = _
    exact (prod.map_map _ _ _ _).symm

theorem productAction_fst {A : Type*} [Group A]
    (a : A →* CategoryTheory.Aut Q.quotient) (b : A →* CategoryTheory.Aut R.quotient) (t : A) :
    (productAction k Q R a b t).hom ≫ prod.fst = prod.fst ≫ (a t).hom :=
  prod.map_fst _ _

theorem productAction_snd {A : Type*} [Group A]
    (a : A →* CategoryTheory.Aut Q.quotient) (b : A →* CategoryTheory.Aut R.quotient) (t : A) :
    (productAction k Q R a b t).hom ≫ prod.snd = prod.snd ≫ (b t).hom :=
  prod.map_snd _ _

end Feit.HomogeneousQuotientOrbitTranslationR8
