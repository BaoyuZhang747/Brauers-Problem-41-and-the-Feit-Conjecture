import Feit.AlgebraicHomogeneousQuotientStatementR8

/-! Independent scheme actions and their full scheme-theoretic stabilizers.
Every action law and every stabilizer factorization is on morphisms from an
arbitrary scheme over the base. No reduced replacement of a stabilizer and
no restriction to geometric or finite-field points is made.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.AlgebraicSchemeActionR8
universe u
variable (k : Type u) [Field k]

/-- The actual base scheme as an object over itself. -/
def base : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- The structural morphism to that actual base object. -/
def baseMap (T : Over (Spec (CommRingCat.of k))) : T ⟶ base k :=
  Over.homMk T.hom (by simp [base])

structure Action (G : Grp (Over (Spec (CommRingCat.of k))))
    (X : Over (Spec (CommRingCat.of k))) where
  action : G.X ⨯ X ⟶ X
  one : ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ X),
    prod.lift (1 : T ⟶ G.X) x ≫ action = x
  mul : ∀ (T : Over (Spec (CommRingCat.of k))) (g g' : T ⟶ G.X) (x : T ⟶ X),
    prod.lift (g*g') x ≫ action = prod.lift g (prod.lift g' x ≫ action) ≫ action

/-- The literal orbit map g ↦ g·o, including its base-field structure. -/
def orbitMap {G : Grp (Over (Spec (CommRingCat.of k)))}
    {X : Over (Spec (CommRingCat.of k))} (a : Action k G X) (o : base k ⟶ X) : G.X ⟶ X :=
  prod.lift (𝟙 G.X) (baseMap k G.X ≫ o) ≫ a.action

/-- The specified subgroup is the full stabilizer, on every test scheme.
The unique factorization retains possible nonreduced subgroup structure. -/
def IsFullStabilizer {G H : Grp (Over (Spec (CommRingCat.of k)))}
    {X : Over (Spec (CommRingCat.of k))} (a : Action k G X) (o : base k ⟶ X)
    (i : H ⟶ G) : Prop :=
  ∀ (T : Over (Spec (CommRingCat.of k))) (g : T ⟶ G.X),
    (prod.lift g (baseMap k T ≫ o) ≫ a.action = baseMap k T ≫ o) ↔
      ∃! h : T ⟶ H.X, h ≫ i.hom.hom = g

end Feit.AlgebraicSchemeActionR8
