import Feit.HomogeneousQuotientAutomorphismsR8

/-! Actual ambient commutation and the literal diagonal-orbit square
descend through homogeneous quotients. The argument uses morphisms of
schemes and the universal quotient property over every test scheme. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.HomogeneousQuotientAutomorphismNaturalityR8
open AlgebraicHomogeneousQuotientStatementR8 HomogeneousQuotientDescentR8
open HomogeneousQuotientAutomorphismsR8
universe u
variable (k : Type u) [Field k]

theorem natural {G H G' J : Grp (Over (Spec (CommRingCat.of k)))}
    {i : H ⟶ G} {j : J ⟶ G'}
    (Q : QuotientData k G H i) (R : QuotientData k G' J j)
    (F : G ⟶ G') (u : H ⟶ J) (hu : i ≫ F = u ≫ j)
    (a : CategoryTheory.Aut G) (b : CategoryTheory.Aut G')
    (s : CategoryTheory.Aut H) (t : CategoryTheory.Aut J)
    (hs : i ≫ a.hom = s.hom ≫ i) (ht : j ≫ b.hom = t.hom ≫ j)
    (hab : a.hom ≫ F = F ≫ b.hom) :
    (quotientIso k Q Q a s hs).hom ≫ inducedMap k Q R F u hu =
      inducedMap k Q R F u hu ≫ (quotientIso k R R b t ht).hom := by
  have he := congrArg (fun v : G ⟶ G' => v.hom.hom) hab
  simp only [Grp.comp_hom_hom] at he
  apply hom_ext k Q R.quotient
  change Q.quotientMap ≫ (inducedMap k Q Q a.hom s.hom hs ≫ inducedMap k Q R F u hu) =
    Q.quotientMap ≫ (inducedMap k Q R F u hu ≫ inducedMap k R R b.hom t.hom ht)
  rw [←Category.assoc,inducedMap_fac,Category.assoc,inducedMap_fac,
    ←Category.assoc,he,Category.assoc,←inducedMap_fac k R R b.hom t.hom ht]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun v : G.X ⟶ R.quotient => v ≫ inducedMap k R R b.hom t.hom ht)
      (inducedMap_fac k Q R F u hu).symm).trans (Category.assoc _ _ _))

theorem orbit_square {G H J O : Grp (Over (Spec (CommRingCat.of k)))}
    {i : H ⟶ G} {j : J ⟶ G} {l : O ⟶ G}
    (Q : QuotientData k G H i) (R : QuotientData k G J j) (W : QuotientData k G O l)
    (orbit : W.quotient ⟶ Q.quotient ⨯ R.quotient)
    (ho : W.quotientMap ≫ orbit = prod.lift Q.quotientMap R.quotientMap)
    (a : CategoryTheory.Aut G) (s : CategoryTheory.Aut H)
    (t : CategoryTheory.Aut J) (v : CategoryTheory.Aut O)
    (hs : i ≫ a.hom = s.hom ≫ i) (ht : j ≫ a.hom = t.hom ≫ j)
    (hv : l ≫ a.hom = v.hom ≫ l) :
    (quotientIso k W W a v hv).hom ≫ orbit = orbit ≫
      prod.map (quotientIso k Q Q a s hs).hom (quotientIso k R R a t ht).hom := by
  apply hom_ext k W (Q.quotient ⨯ R.quotient)
  change W.quotientMap ≫ (inducedMap k W W a.hom v.hom hv ≫ orbit) =
    W.quotientMap ≫ (orbit ≫ prod.map (inducedMap k Q Q a.hom s.hom hs)
      (inducedMap k R R a.hom t.hom ht))
  rw [←Category.assoc,inducedMap_fac,Category.assoc,ho,
    ←Category.assoc,ho,prod.comp_lift,prod.lift_map,inducedMap_fac,inducedMap_fac]

end Feit.HomogeneousQuotientAutomorphismNaturalityR8
