import Feit.AlgebraicHomogeneousQuotientStatementR8

/-! Genuine scheme descent through specified homogeneous quotients.
All conclusions are derived from the actual quotient universal property.
The subgroup morphism square is literal; subgroup normality and pointwise
surjectivity on arbitrary test algebras are never used. In particular a
polynomial Frobenius may descend as a morphism without being an isomorphism.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientDescentR8
open AlgebraicHomogeneousQuotientStatementR8
universe u
variable (k : Type u) [Field k]
variable {G H G' H' : Grp (Over (Spec (CommRingCat.of k)))}
variable {i : H ⟶ G} {j : H' ⟶ G'}

/-- Right invariance is valid for maps from every scheme over the base. -/
theorem right_invariant_points (Q : QuotientData k G H i)
    (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) (h : T ⟶ H.X) :
    (g * (h ≫ i.hom.hom)) ≫ Q.quotientMap = g ≫ Q.quotientMap := by
  have he := congrArg (fun f => prod.lift g h ≫ f) Q.right_invariant
  simpa only [rightMultiply, MonObj.comp_mul_assoc, Category.assoc,
    prod.lift_fst, prod.lift_snd, prod.lift_fst_assoc, prod.lift_snd_assoc] using he

/-- The universal quotient map detects equality of actual scheme maps. -/
theorem hom_ext (Q : QuotientData k G H i) (T : Over (Spec (CommRingCat.of k)))
    (a b : Q.quotient ⟶ T) (h : Q.quotientMap ≫ a = Q.quotientMap ≫ b) : a=b := by
  have hi : rightMultiply k G H i ≫ (Q.quotientMap ≫ a) =
      (prod.fst : G.X ⨯ H.X ⟶ G.X) ≫ (Q.quotientMap ≫ a) := by
    simpa only [Category.assoc] using congrArg (fun f => f ≫ a) Q.right_invariant
  obtain ⟨c,hc,hu⟩ := Q.descent T (Q.quotientMap ≫ a) hi
  exact (hu a rfl).trans (hu b h.symm).symm

def descend (Q : QuotientData k G H i) (T : Over (Spec (CommRingCat.of k)))
    (f : G.X ⟶ T)
    (hf : rightMultiply k G H i ≫ f = (prod.fst : G.X ⨯ H.X ⟶ G.X) ≫ f) :
    Q.quotient ⟶ T :=
  Classical.choose (Q.descent T f hf).exists

theorem descend_fac (Q : QuotientData k G H i) (T : Over (Spec (CommRingCat.of k)))
    (f : G.X ⟶ T)
    (hf : rightMultiply k G H i ≫ f = (prod.fst : G.X ⨯ H.X ⟶ G.X) ≫ f) :
    Q.quotientMap ≫ descend k Q T f hf = f :=
  Classical.choose_spec (Q.descent T f hf).exists

theorem descend_unique (Q : QuotientData k G H i) (T : Over (Spec (CommRingCat.of k)))
    (f : G.X ⟶ T)
    (hf : rightMultiply k G H i ≫ f = (prod.fst : G.X ⨯ H.X ⟶ G.X) ≫ f)
    (a : Q.quotient ⟶ T) (ha : Q.quotientMap ≫ a=f) : a=descend k Q T f hf :=
  hom_ext k Q T a (descend k Q T f hf) (ha.trans (descend_fac k Q T f hf).symm)

/-- An actual group-map square supplies the invariance required for descent. -/
theorem map_invariant (R : QuotientData k G' H' j) (F : G ⟶ G') (s : H ⟶ H')
    (hs : i ≫ F = s ≫ j) :
    rightMultiply k G H i ≫ (F.hom.hom ≫ R.quotientMap) =
      (prod.fst : G.X ⨯ H.X ⟶ G.X) ≫ (F.hom.hom ≫ R.quotientMap) := by
  have hs' : i.hom.hom ≫ F.hom.hom = s.hom.hom ≫ j.hom.hom :=
    congrArg (fun f : H ⟶ G' => f.hom.hom) hs
  change ((prod.fst : G.X ⨯ H.X ⟶ G.X) * (prod.snd ≫ i.hom.hom)) ≫
    (F.hom.hom ≫ R.quotientMap) = _
  rw [← Category.assoc, MonObj.mul_comp, Category.assoc, hs']
  exact right_invariant_points k R (G.X ⨯ H.X)
    (prod.fst ≫ F.hom.hom) (prod.snd ≫ s.hom.hom)

def inducedMap (Q : QuotientData k G H i) (R : QuotientData k G' H' j)
    (F : G ⟶ G') (s : H ⟶ H') (hs : i ≫ F = s ≫ j) : Q.quotient ⟶ R.quotient :=
  descend k Q R.quotient (F.hom.hom ≫ R.quotientMap) (map_invariant k R F s hs)

theorem inducedMap_fac (Q : QuotientData k G H i) (R : QuotientData k G' H' j)
    (F : G ⟶ G') (s : H ⟶ H') (hs : i ≫ F = s ≫ j) :
    Q.quotientMap ≫ inducedMap k Q R F s hs = F.hom.hom ≫ R.quotientMap :=
  descend_fac k Q R.quotient (F.hom.hom ≫ R.quotientMap) (map_invariant k R F s hs)

theorem inducedMap_unique (Q : QuotientData k G H i) (R : QuotientData k G' H' j)
    (F : G ⟶ G') (s : H ⟶ H') (hs : i ≫ F = s ≫ j)
    (a : Q.quotient ⟶ R.quotient)
    (ha : Q.quotientMap ≫ a = F.hom.hom ≫ R.quotientMap) :
    a=inducedMap k Q R F s hs :=
  descend_unique k Q R.quotient (F.hom.hom ≫ R.quotientMap)
    (map_invariant k R F s hs) a ha

end Feit.HomogeneousQuotientDescentR8
