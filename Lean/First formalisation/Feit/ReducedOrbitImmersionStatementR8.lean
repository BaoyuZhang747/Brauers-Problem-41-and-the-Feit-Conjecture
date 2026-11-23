import Feit.AlgebraicSchemeActionR8
import Feit.LocallyClosedSchemeFactorR8
import Feit.ImportedAlgebraicGeometryPropertiesR6
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! PROPOSED OLD EXTERNAL INTERFACE — NOT APPROVED FOR USE.
Definition-only reduced-orbit prototype from Milne, Algebraic Groups,
corrected 2022, 7.4(b) and 7.12, restricted to an algebraically closed base.

The ambient algebraic group, action, point, full scheme stabilizer, existing
homogeneous quotient, canonical orbit-map square, and locally closed scheme
factorization are literal objects and maps. The stabilizer is not replaced
by its reduction. There is no axiom, inhabitant, chosen Lang locus, geometric
point-only criterion, or claim that the orbit is closed. Separate complete
source review, strict expanded-type checking, and root registration are
required before consuming the proposed Statement.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry Limits
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.ReducedOrbitImmersionStatementR8
open AlgebraicSchemeActionR8 AlgebraicHomogeneousQuotientStatementR8
universe u
variable (k : Type u) [Field k]

/-- A locally closed presentation of the canonical map from the actual
stabilizer quotient, with its literal orbit-map square. -/
structure OrbitPresentation
    {G H : Grp (Over (Spec (CommRingCat.of k)))}
    {i : H ⟶ G} {X : Over (Spec (CommRingCat.of k))}
    (a : Action k G X) (o : base k ⟶ X) (Q : QuotientData k G H i) where
  immersion : Q.quotient ⟶ X
  quotient_square : Q.quotientMap ≫ immersion = orbitMap k a o
  locallyClosed : LocallyClosedSchemeFactorR8.Factorization immersion.left

/-- Proposed universal published orbit theorem. All finiteness,
separatedness and reducedness hypotheses refer to actual scheme objects.
No source-character, weight, Frobenius or manuscript conclusion appears. -/
def Statement [IsAlgClosed k] : Prop :=
  ∀ (G H : Grp (Over (Spec (CommRingCat.of k)))) (i : H ⟶ G)
    (X : Over (Spec (CommRingCat.of k))) (a : Action k G X) (o : base k ⟶ X),
    LocallyOfFiniteType G.X.hom → QuasiCompact G.X.hom → IsAffine G.X.left →
    IsReduced G.X.left →
    LocallyOfFiniteType H.X.hom → QuasiCompact H.X.hom →
    IsClosedImmersion i.hom.hom.left →
    LocallyOfFiniteType X.hom → QuasiCompact X.hom →
    IsClosedImmersion (pullback.diagonal X.hom) →
    IsFullStabilizer k a o i →
    ∀ (Q : QuotientData k G H i), Nonempty (OrbitPresentation k a o Q)

end Feit.ReducedOrbitImmersionStatementR8
