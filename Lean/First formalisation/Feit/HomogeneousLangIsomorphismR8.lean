import Feit.HomogeneousLangDiagramActionR8

/-! Actual isomorphisms of the defining quotient/orbit diagrams induce an
isomorphism of the literal scheme Lang pullbacks. Both projections and every
test-scheme lift are retained. No finite-point comparison or cohomology is
assumed; this is the geometric transport used for the chosen conjugate Levi. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousLangIsomorphismR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousLangFiberR8
universe u
variable (k : Type u) [Field k]
variable {G H J G' H' J' : Grp (Over (Spec (CommRingCat.of k)))}
  {i : H ⟶ G} {j : J ⟶ G} {i' : H' ⟶ G'} {j' : J' ⟶ G'}
variable (Q : QuotientData k G H i) (R : QuotientData k G J j)
  (F : G ⟶ G) (s : H ⟶ J) (hs : i ≫ F=s ≫ j)
  {Z : Over (Spec (CommRingCat.of k))} (orbit : Z ⟶ Q.quotient ⨯ R.quotient)
variable (Q' : QuotientData k G' H' i') (R' : QuotientData k G' J' j')
  (F' : G' ⟶ G') (s' : H' ⟶ J') (hs' : i' ≫ F'=s' ≫ j')
  {Z' : Over (Spec (CommRingCat.of k))} (orbit' : Z' ⟶ Q'.quotient ⨯ R'.quotient)

def map (a : Q.quotient ⟶ Q'.quotient) (b : Z ⟶ Z')
    (c : Q.quotient ⨯ R.quotient ⟶ Q'.quotient ⨯ R'.quotient)
    (ha : a ≫ graphMap k Q' R' F' s' hs'=graphMap k Q R F s hs ≫ c)
    (hb : b ≫ orbit'=orbit ≫ c) :
    locus k Q R F s hs orbit ⟶ locus k Q' R' F' s' hs' orbit' :=
  lift k Q' R' F' s' hs' orbit' _
    (toOrbit k Q R F s hs orbit ≫ b)
    (toQuotient k Q R F s hs orbit ≫ a) (by
      rw [Category.assoc,hb,←Category.assoc,square,Category.assoc,
        ←ha,←Category.assoc])

theorem map_toOrbit (a : Q.quotient ⟶ Q'.quotient) (b : Z ⟶ Z')
    (c : Q.quotient ⨯ R.quotient ⟶ Q'.quotient ⨯ R'.quotient)
    (ha : a ≫ graphMap k Q' R' F' s' hs'=graphMap k Q R F s hs ≫ c)
    (hb : b ≫ orbit'=orbit ≫ c) :
    map k Q R F s hs orbit Q' R' F' s' hs' orbit' a b c ha hb ≫
      toOrbit k Q' R' F' s' hs' orbit'=toOrbit k Q R F s hs orbit ≫ b :=
  lift_toOrbit k Q' R' F' s' hs' orbit' _ _ _ _

theorem map_toQuotient (a : Q.quotient ⟶ Q'.quotient) (b : Z ⟶ Z')
    (c : Q.quotient ⨯ R.quotient ⟶ Q'.quotient ⨯ R'.quotient)
    (ha : a ≫ graphMap k Q' R' F' s' hs'=graphMap k Q R F s hs ≫ c)
    (hb : b ≫ orbit'=orbit ≫ c) :
    map k Q R F s hs orbit Q' R' F' s' hs' orbit' a b c ha hb ≫
      toQuotient k Q' R' F' s' hs' orbit'=toQuotient k Q R F s hs orbit ≫ a :=
  lift_toQuotient k Q' R' F' s' hs' orbit' _ _ _ _

private theorem inverse_square {X Y X' Y' : Over (Spec (CommRingCat.of k))}
    (a : X ≅ X') (b : Y ≅ Y') (f : X ⟶ Y) (g : X' ⟶ Y')
    (h : a.hom ≫ g=f ≫ b.hom) : a.inv ≫ f=g ≫ b.inv := by
  calc
    a.inv ≫ f=(a.inv ≫ (f ≫ b.hom)) ≫ b.inv := by
      simp only [Category.assoc,b.hom_inv_id,Category.comp_id]
    _=(a.inv ≫ (a.hom ≫ g)) ≫ b.inv := by rw [h]
    _=g ≫ b.inv := by
      simp only [←Category.assoc,a.inv_hom_id,Category.id_comp]

def iso (a : Q.quotient ≅ Q'.quotient) (b : Z ≅ Z')
    (c : Q.quotient ⨯ R.quotient ≅ Q'.quotient ⨯ R'.quotient)
    (ha : a.hom ≫ graphMap k Q' R' F' s' hs'=graphMap k Q R F s hs ≫ c.hom)
    (hb : b.hom ≫ orbit'=orbit ≫ c.hom) :
    locus k Q R F s hs orbit ≅ locus k Q' R' F' s' hs' orbit' where
  hom := map k Q R F s hs orbit Q' R' F' s' hs' orbit' a.hom b.hom c.hom ha hb
  inv := map k Q' R' F' s' hs' orbit' Q R F s hs orbit a.inv b.inv c.inv
    (inverse_square k a c _ _ ha) (inverse_square k b c _ _ hb)
  hom_inv_id := by
    apply HomogeneousLangDiagramActionR8.hom_ext k Q R F s hs orbit
    · rw [Category.assoc,map_toOrbit,←Category.assoc,map_toOrbit,
        Category.assoc,b.hom_inv_id,Category.comp_id,Category.id_comp]
    · rw [Category.assoc,map_toQuotient,←Category.assoc,map_toQuotient,
        Category.assoc,a.hom_inv_id,Category.comp_id,Category.id_comp]
  inv_hom_id := by
    apply HomogeneousLangDiagramActionR8.hom_ext k Q' R' F' s' hs' orbit'
    · rw [Category.assoc,map_toOrbit,←Category.assoc,map_toOrbit,
        Category.assoc,b.inv_hom_id,Category.comp_id,Category.id_comp]
    · rw [Category.assoc,map_toQuotient,←Category.assoc,map_toQuotient,
        Category.assoc,a.inv_hom_id,Category.comp_id,Category.id_comp]

theorem iso_toOrbit (a : Q.quotient ≅ Q'.quotient) (b : Z ≅ Z')
    (c : Q.quotient ⨯ R.quotient ≅ Q'.quotient ⨯ R'.quotient)
    (ha : a.hom ≫ graphMap k Q' R' F' s' hs'=graphMap k Q R F s hs ≫ c.hom)
    (hb : b.hom ≫ orbit'=orbit ≫ c.hom) :
    (iso k Q R F s hs orbit Q' R' F' s' hs' orbit' a b c ha hb).hom ≫
      toOrbit k Q' R' F' s' hs' orbit'=toOrbit k Q R F s hs orbit ≫ b.hom :=
  map_toOrbit k Q R F s hs orbit Q' R' F' s' hs' orbit' a.hom b.hom c.hom ha hb

theorem iso_toQuotient (a : Q.quotient ≅ Q'.quotient) (b : Z ≅ Z')
    (c : Q.quotient ⨯ R.quotient ≅ Q'.quotient ⨯ R'.quotient)
    (ha : a.hom ≫ graphMap k Q' R' F' s' hs'=graphMap k Q R F s hs ≫ c.hom)
    (hb : b.hom ≫ orbit'=orbit ≫ c.hom) :
    (iso k Q R F s hs orbit Q' R' F' s' hs' orbit' a b c ha hb).hom ≫
      toQuotient k Q' R' F' s' hs' orbit'=toQuotient k Q R F s hs orbit ≫ a.hom :=
  map_toQuotient k Q R F s hs orbit Q' R' F' s' hs' orbit' a.hom b.hom c.hom ha hb

end Feit.HomogeneousLangIsomorphismR8
