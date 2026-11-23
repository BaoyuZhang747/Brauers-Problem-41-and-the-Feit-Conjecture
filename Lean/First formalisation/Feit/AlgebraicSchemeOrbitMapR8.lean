import Feit.AlgebraicSchemeActionR8
import Feit.HomogeneousQuotientDescentR8

/-! Constructive canonical orbit map on an existing stabilizer quotient.
Its existence and uniqueness follow from the actual quotient universal
property. No orbit-immersion Statement is imported or consumed here.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.AlgebraicSchemeOrbitMapR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
open HomogeneousQuotientDescentR8
universe u
variable (k : Type u) [Field k]
variable {G H : Grp (Over (Spec (CommRingCat.of k)))} {i : H ⟶ G}
variable {X : Over (Spec (CommRingCat.of k))}

@[reassoc]
theorem baseMap_natural {T T' : Over (Spec (CommRingCat.of k))} (f : T ⟶ T') :
    f ≫ baseMap k T' = baseMap k T := by
  apply Over.OverMorphism.ext
  exact f.w

theorem orbitMap_comp (a : Action k G X) (o : base k ⟶ X)
    (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X) :
    g ≫ orbitMap k a o = prod.lift g (baseMap k T ≫ o) ≫ a.action := by
  simp only [orbitMap, prod.comp_lift_assoc, Category.comp_id, baseMap_natural_assoc]

/-- The full stabilizer and actual closed inclusion imply right invariance
of the orbit map as a morphism of schemes. -/
theorem orbitMap_invariant (a : Action k G X) (o : base k ⟶ X)
    (hi : IsClosedImmersion i.hom.hom.left) (hs : IsFullStabilizer k a o i) :
    rightMultiply k G H i ≫ orbitMap k a o =
      (prod.fst : G.X ⨯ H.X ⟶ G.X) ≫ orbitMap k a o := by
  letI := hi
  letI : Mono i.hom.hom := Over.mono_of_mono_left i.hom.hom
  have hp : ∃! h : G.X ⨯ H.X ⟶ H.X,
      h ≫ i.hom.hom = prod.snd ≫ i.hom.hom := by
    refine ⟨prod.snd,rfl,?_⟩
    intro h hh
    exact (cancel_mono i.hom.hom).mp hh
  have he := (hs (G.X ⨯ H.X) (prod.snd ≫ i.hom.hom)).mpr hp
  rw [orbitMap_comp, orbitMap_comp]
  change prod.lift ((prod.fst : G.X ⨯ H.X ⟶ G.X) * (prod.snd ≫ i.hom.hom))
    (baseMap k (G.X ⨯ H.X) ≫ o) ≫ a.action = _
  exact (a.mul (G.X ⨯ H.X) prod.fst (prod.snd ≫ i.hom.hom)
    (baseMap k (G.X ⨯ H.X) ≫ o)).trans (by rw [he])

def quotientOrbit (a : Action k G X) (o : base k ⟶ X)
    (hi : IsClosedImmersion i.hom.hom.left) (hs : IsFullStabilizer k a o i)
    (Q : QuotientData k G H i) : Q.quotient ⟶ X :=
  descend k Q X (orbitMap k a o) (orbitMap_invariant k a o hi hs)

theorem quotientOrbit_square (a : Action k G X) (o : base k ⟶ X)
    (hi : IsClosedImmersion i.hom.hom.left) (hs : IsFullStabilizer k a o i)
    (Q : QuotientData k G H i) :
    Q.quotientMap ≫ quotientOrbit k a o hi hs Q = orbitMap k a o :=
  descend_fac k Q X (orbitMap k a o) (orbitMap_invariant k a o hi hs)

theorem quotientOrbit_unique (a : Action k G X) (o : base k ⟶ X)
    (hi : IsClosedImmersion i.hom.hom.left) (hs : IsFullStabilizer k a o i)
    (Q : QuotientData k G H i) (f : Q.quotient ⟶ X)
    (hf : Q.quotientMap ≫ f = orbitMap k a o) :
    f = quotientOrbit k a o hi hs Q :=
  descend_unique k Q X (orbitMap k a o) (orbitMap_invariant k a o hi hs) f hf

end Feit.AlgebraicSchemeOrbitMapR8
