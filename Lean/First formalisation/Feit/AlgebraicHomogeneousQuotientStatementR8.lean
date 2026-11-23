import Feit.ImportedAlgebraicGeometryGroupAffineR6
import Feit.ImportedAlgebraicGeometryMorphismsClosedImmersionR6
import Mathlib.RingTheory.Flat.Basic

/-! PROPOSED OLD EXTERNAL INTERFACE — NOT APPROVED FOR USE.

This definition-only prototype records the actual homogeneous-space quotient
of a specified closed algebraic subgroup. Its universal existence statement
is proposed from Milne, Algebraic Groups (corrected 2022), 5.28 together with
8.44 for separatedness. It is neither an axiom nor an inhabitant of that
statement. Independent source/type/axiom review and root registration are
required before any application.

The quotient is a genuine scheme with its actual quotient morphism and action.
The torsor comparison has the prescribed two projections (g,h) ↦ (g,gh).
Faithful flatness means underlying surjectivity and flatness on the actual
stalk maps. No pointwise surjectivity on arbitrary base algebras, naive coset
identification, affineness of the quotient, or closedness of a Lang locus is
asserted. Neither subgroup normality nor any Feit-specific predicate appears.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.AlgebraicHomogeneousQuotientStatementR8

universe u

/-- The usual stalk formulation of flatness, on the literal map of schemes.
This is a fixed ring-theoretic condition, not an unspecified geometric oracle. -/
def StalkFlat {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ x : X,
    letI : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
      (f.stalkMap x).hom.toAlgebra
    Module.Flat (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)

variable (k : Type u) [Field k]

/-- Right multiplication by the specified embedded subgroup. -/
def rightMultiply (G H : Grp (Over (Spec (CommRingCat.of k)))) (i : H ⟶ G) :
    G.X ⨯ H.X ⟶ G.X :=
  (prod.fst : G.X ⨯ H.X ⟶ G.X) * (prod.snd ≫ i.hom.hom)

/-- Actual quotient geometry. The action laws are tested on morphisms from
every scheme over k, so they are scheme laws, not merely rational-point laws. -/
structure QuotientData (G H : Grp (Over (Spec (CommRingCat.of k)))) (i : H ⟶ G) where
  quotient : Over (Spec (CommRingCat.of k))
  quotient_locallyOfFiniteType : LocallyOfFiniteType quotient.hom
  quotient_quasiCompact : QuasiCompact quotient.hom
  quotient_closedDiagonal : IsClosedImmersion (pullback.diagonal quotient.hom)
  quotientMap : G.X ⟶ quotient
  quotientMap_surjective : Surjective quotientMap.left
  quotientMap_stalkFlat : StalkFlat quotientMap.left
  action : G.X ⨯ quotient ⟶ quotient
  action_one : ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ quotient),
    prod.lift (1 : T ⟶ G.X) x ≫ action=x
  action_mul : ∀ (T : Over (Spec (CommRingCat.of k)))
      (g g' : T ⟶ G.X) (x : T ⟶ quotient),
    prod.lift (g*g') x ≫ action=prod.lift g (prod.lift g' x ≫ action) ≫ action
  action_quotientMap : ∀ (T : Over (Spec (CommRingCat.of k))) (g g' : T ⟶ G.X),
    (g*g') ≫ quotientMap=prod.lift g (g' ≫ quotientMap) ≫ action
  right_invariant : rightMultiply k G H i ≫ quotientMap=
    (prod.fst : G.X ⨯ H.X ⟶ G.X) ≫ quotientMap
  torsorIso : (G.X ⨯ H.X).left ≅ pullback quotientMap.left quotientMap.left
  torsor_fst : torsorIso.hom ≫ pullback.fst quotientMap.left quotientMap.left=
    (prod.fst : G.X ⨯ H.X ⟶ G.X).left
  torsor_snd : torsorIso.hom ≫ pullback.snd quotientMap.left quotientMap.left=
    (rightMultiply k G H i).left
  descent : ∀ (T : Over (Spec (CommRingCat.of k))) (f : G.X ⟶ T),
    rightMultiply k G H i ≫ f=(prod.fst : G.X ⨯ H.X ⟶ G.X) ≫ f →
      ∃! d : quotient ⟶ T, quotientMap ≫ d=f

/-- Proposed universal published theorem, restricted to finite-type affine
ambient groups. It provides no inhabitant, and has no original-source or
desired-conclusion parameter. The subgroup is closed, but need not be normal. -/
def Statement : Prop :=
  ∀ (G H : Grp (Over (Spec (CommRingCat.of k)))) (i : H ⟶ G),
    LocallyOfFiniteType G.X.hom → QuasiCompact G.X.hom → IsAffine G.X.left →
    LocallyOfFiniteType H.X.hom → QuasiCompact H.X.hom →
    IsClosedImmersion i.hom.hom.left → Nonempty (QuotientData k G H i)

end Feit.AlgebraicHomogeneousQuotientStatementR8
