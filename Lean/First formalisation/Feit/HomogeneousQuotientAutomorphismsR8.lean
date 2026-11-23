import Feit.HomogeneousQuotientDescentR8

/-! Actual ambient and subgroup isomorphisms induce isomorphisms of the
specified homogeneous quotients. The literal inclusion square is retained.
For a group of ambient automorphisms, the quotient action laws follow from
the quotient universal property; auxiliary subgroup lifts need no extra
coherence premise. No pointwise surjectivity on test schemes is used. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientAutomorphismsR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
universe u
variable (k : Type u) [Field k]
variable {G H G' H' : Grp (Over (Spec (CommRingCat.of k)))}
variable {i : H ⟶ G} {j : H' ⟶ G'}

theorem inverse_square (a : G ≅ G') (s : H ≅ H')
    (hs : i ≫ a.hom = s.hom ≫ j) : j ≫ a.inv = s.inv ≫ i := by
  calc
    j ≫ a.inv = (s.inv ≫ (s.hom ≫ j)) ≫ a.inv := by
      rw [←Category.assoc,s.inv_hom_id,Category.id_comp]
    _ = (s.inv ≫ (i ≫ a.hom)) ≫ a.inv := by rw [hs]
    _ = s.inv ≫ i := by simp only [Category.assoc,a.hom_inv_id,Category.comp_id]

def quotientIso (Q : QuotientData k G H i) (R : QuotientData k G' H' j)
    (a : G ≅ G') (s : H ≅ H') (hs : i ≫ a.hom = s.hom ≫ j) :
    Q.quotient ≅ R.quotient where
  hom := inducedMap k Q R a.hom s.hom hs
  inv := inducedMap k R Q a.inv s.inv (inverse_square k a s hs)
  hom_inv_id := by
    apply hom_ext k Q Q.quotient
    rw [←Category.assoc,inducedMap_fac,Category.assoc,inducedMap_fac,
      ←Category.assoc,←Grp.comp_hom_hom,a.hom_inv_id,Grp.id_hom_hom,
      Category.id_comp,Category.comp_id]
  inv_hom_id := by
    apply hom_ext k R R.quotient
    rw [←Category.assoc,inducedMap_fac,Category.assoc,inducedMap_fac,
      ←Category.assoc,←Grp.comp_hom_hom,a.inv_hom_id,Grp.id_hom_hom,
      Category.id_comp,Category.comp_id]

theorem quotientIso_square (Q : QuotientData k G H i) (R : QuotientData k G' H' j)
    (a : G ≅ G') (s : H ≅ H') (hs : i ≫ a.hom = s.hom ≫ j) :
    Q.quotientMap ≫ (quotientIso k Q R a s hs).hom = a.hom.hom.hom ≫ R.quotientMap :=
  inducedMap_fac k Q R a.hom s.hom hs

theorem quotientIso_point (Q : QuotientData k G H i) (R : QuotientData k G' H' j)
    (a : G ≅ G') (s : H ≅ H') (hs : i ≫ a.hom = s.hom ≫ j)
    (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    (g ≫ Q.quotientMap) ≫ (quotientIso k Q R a s hs).hom =
      (g ≫ a.hom.hom.hom) ≫ R.quotientMap := by
  rw [Category.assoc,quotientIso_square,←Category.assoc]

variable {B : Type*} [Group B]
variable (Q : QuotientData k G H i) (a : B →* CategoryTheory.Aut G)
variable (s : B → CategoryTheory.Aut H) (hs : ∀ x, i ≫ (a x).hom = (s x).hom ≫ i)

def action : B →* CategoryTheory.Aut Q.quotient where
  toFun x := quotientIso k Q Q (a x) (s x) (hs x)
  map_one' := by
    apply CategoryTheory.Aut.ext
    apply hom_ext k Q Q.quotient
    change Q.quotientMap ≫ inducedMap k Q Q (a 1).hom (s 1).hom (hs 1) =
      Q.quotientMap ≫ 𝟙 Q.quotient
    rw [inducedMap_fac,map_one]
    change (𝟙 G.X) ≫ Q.quotientMap = Q.quotientMap ≫ 𝟙 Q.quotient
    rw [Category.id_comp,Category.comp_id]
  map_mul' x y := by
    apply CategoryTheory.Aut.ext
    apply hom_ext k Q Q.quotient
    change Q.quotientMap ≫ inducedMap k Q Q (a (x*y)).hom (s (x*y)).hom (hs (x*y)) =
      Q.quotientMap ≫ (inducedMap k Q Q (a y).hom (s y).hom (hs y) ≫
        inducedMap k Q Q (a x).hom (s x).hom (hs x))
    rw [inducedMap_fac,←Category.assoc,inducedMap_fac,Category.assoc,inducedMap_fac,
      map_mul]
    change ((a y).hom.hom.hom ≫ (a x).hom.hom.hom) ≫ Q.quotientMap =
      (a y).hom.hom.hom ≫ ((a x).hom.hom.hom ≫ Q.quotientMap)
    exact Category.assoc _ _ _

theorem action_square (x : B) :
    Q.quotientMap ≫ (action k Q a s hs x).hom = (a x).hom.hom.hom ≫ Q.quotientMap :=
  quotientIso_square k Q Q (a x) (s x) (hs x)

theorem action_point (x : B) (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    (g ≫ Q.quotientMap) ≫ (action k Q a s hs x).hom =
      (g ≫ (a x).hom.hom.hom) ≫ Q.quotientMap :=
  quotientIso_point k Q Q (a x) (s x) (hs x) T g

end Feit.HomogeneousQuotientAutomorphismsR8
