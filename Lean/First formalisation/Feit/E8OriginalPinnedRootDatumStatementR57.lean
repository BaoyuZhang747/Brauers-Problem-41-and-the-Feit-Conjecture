import Feit.E8A4PairCentralIsogenyStatementR57
import Feit.AlgebraicSchemeBasePointsR8

/-! DEFINITION-ONLY precise structural input on FIXED original carriers.

The intended G is the specified split algebraic E8 group, D its GIVEN
maximal torus, j its inclusion, and coordinates the natural character
dictionary on the SAME original lattice L. The given roots and pairing
are its actual pinned root datum. The point subgroup U is the original
root subgroup family under the SAME eG, not an independently chosen model.

The natural families below record the all-algebra values of the original
root and coroot morphisms, including their defining torus identities.
Their interpretation as the actual root datum is established structural
background: the precise pinned/root-datum identification, not a new E8
classification proof. No inhabitant or theorem for arbitrary carriers is
asserted. ROOT precise-source review and original applicability are gates.

The native R50 lattice normalization/root transport and the same-point
centralizer construction remain distinct original deductions. This input
does not assert their restricted A4+A4 datum, central isogeny, Frobenius
lift, finite Carter form, HC label, field or matched conclusion.
-/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalPinnedRootDatumStatementR57
open AlgebraicSchemeActionR8 E8A4PairCentralIsogenyStatementR57
open TypeA4PairGlueLatticeR20

variable (K : Type) [Field K]

/-- Fixed-model root morphism values and their actual torus/coroot squares.
This structure has no supplied inhabitant. Naturality is on every affine
test algebra; no extension of a K-point equivalence is asserted. -/
structure OriginalPinnedRootMaps
    (Galg D : Grp (Over (Spec (CommRingCat.of K)))) (j : D ⟶ Galg)
    (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L D)
    (roots : Set L) (pairing : L → L → ℤ)
    {G : Type} [Group G] (eG : (base K ⟶ Galg.X) ≃* G)
    (U : L → Subgroup G) where
  rootMap : ∀ r : {x : L // x ∈ roots}, ∀ A : CommAlgCat K,
    Multiplicative A →* ((algSpec (CommRingCat.of K)).obj (op A) ⟶ Galg.X)
  root_natural : ∀ (r : {x : L // x ∈ roots}) (A B : CommAlgCat K)
    (f : A ⟶ B) (a : A),
    (algSpec (CommRingCat.of K)).map f.op ≫ rootMap r A (Multiplicative.ofAdd a) =
      rootMap r B (Multiplicative.ofAdd (f.hom a))
  root_injective : ∀ (r : {x : L // x ∈ roots}) (A : CommAlgCat K),
    Function.Injective (rootMap r A)
  original_root_range : ∀ r : {x : L // x ∈ roots},
    (eG.toMonoidHom.comp
      ((AlgebraicSchemeBasePointsR8.pointEquiv K Galg).toMonoidHom.comp
        (rootMap r (CommAlgCat.of K K)))).range = U r.val
  corootMap : ∀ r : {x : L // x ∈ roots}, ∀ A : CommAlgCat K,
    Aˣ →* ((algSpec (CommRingCat.of K)).obj (op A) ⟶ D.X)
  coroot_natural : ∀ (r : {x : L // x ∈ roots}) (A B : CommAlgCat K)
    (f : A ⟶ B) (a : Aˣ),
    (algSpec (CommRingCat.of K)).map f.op ≫ corootMap r A a =
      corootMap r B (Units.map f.hom.toMonoidHom a)
  coroot_evaluation : ∀ (r : {x : L // x ∈ roots}) (A : CommAlgCat K)
    (a : Aˣ) (x : L),
    ((coordinates.evaluation A (corootMap r A a)).toAdd x).toMul =
      a ^ pairing r.val x
  torus_root_conjugation : ∀ (r : {x : L // x ∈ roots}) (A : CommAlgCat K)
    (t : (algSpec (CommRingCat.of K)).obj (op A) ⟶ D.X) (a : A),
    (t ≫ j.hom.hom) * rootMap r A (Multiplicative.ofAdd a) *
        (t ≫ j.hom.hom)⁻¹ =
      rootMap r A (Multiplicative.ofAdd
        ((((coordinates.evaluation A t).toAdd r.val).toMul : A) * a))

/-- The precise source projection is fixed at the original group, torus,
root family and lattice identification. It is not a universal existence
claim for arbitrary values of these arguments. No inhabitant is supplied. -/
def OriginalPinnedRootDatumStatement
    (Galg D : Grp (Over (Spec (CommRingCat.of K)))) (j : D ⟶ Galg)
    (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L D)
    (roots : Set L) (pairing : L → L → ℤ)
    {G : Type} [Group G] (eG : (base K ⟶ Galg.X) ≃* G)
    (U : L → Subgroup G) : Prop :=
  Nonempty (OriginalPinnedRootMaps K Galg D j L coordinates roots pairing eG U)

end Feit.E8OriginalPinnedRootDatumStatementR57
