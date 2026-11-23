import Feit.UnitScaledCoordinatePermutationsR23
import Feit.TypeA4PairTorusWeylQuotientR23

/-! The actual torus/simple-unit subgroup acts on the original root labels.
Unit-scaled root columns derive the action, and the actual torus acts trivially,
so the action descends to the existing quotient. No kernel equality or Weyl
identification is assumed. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairTorusWeylRootActionR23
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootColumnsR21
open TypeA4PairSignedWeylActionR21 TypeA4PairTorusMatricesR21
open TypeA4PairWeylTorusConjugationR21 TypeA4PairQuarterTurnTorusInversionR22
open TypeA4PairTorusWeylSubgroupR23 TypeA4PairTorusWeylQuotientR23
open UnitScaledCoordinatePermutationsR23

attribute [local instance] rootFintype matrixTorus_normal_in_matrixN

variable (k : Type*) [CommRing k]

theorem torus_hasPermutation (t : glued →+ Additive kˣ) :
    HasPermutation (Sum.inr : Root → Index) (torusUnit k t) 1 := by
  refine ⟨fun r => (t r.val).toMul, ?_⟩
  intro r
  exact torus_rootVector k t r

theorem simpleUnit_hasPermutation (i : Fin 8) :
    HasPermutation (Sum.inr : Root → Index) (simpleUnit k i)
      (reflectionPerm (basisRoot i)) := by
  refine ⟨fun r => if pairingHom (basisRoot i).val r.val = 1 then -1 else 1, ?_⟩
  intro r
  change (simpleUnit k i).val.mulVecLin (rootVector k r) =
    (if pairingHom (basisRoot i).val r.val = 1 then (-1 : kˣ) else 1).val •
      rootVector k (reflectionPerm (basisRoot i) r)
  rw [simpleUnit_root]
  split_ifs <;> simp

theorem matrixN_le_preserving :
    matrixN k ≤ preserving (k := k) (Sum.inr : Root → Index) := by
  apply sup_le
  · rintro u ⟨t, rfl⟩
    exact ⟨1, torus_hasPermutation k t.toAdd⟩
  · apply (Subgroup.closure_le _).mpr
    rintro u ⟨i, rfl⟩
    exact ⟨reflectionPerm (basisRoot i), simpleUnit_hasPermutation k i⟩

variable [Nontrivial k]

def rootLabelAction : matrixN k →* Equiv.Perm Root :=
  (action (k := k) (Sum.inr : Root → Index) Sum.inr_injective).comp
    (Subgroup.inclusion (matrixN_le_preserving k))

theorem rootLabelAction_hasPermutation (u : matrixN k) :
    HasPermutation (Sum.inr : Root → Index) u.val (rootLabelAction k u) :=
  action_hasPermutation _ Sum.inr_injective
    (Subgroup.inclusion (matrixN_le_preserving k) u)

theorem rootLabelAction_simple (i : Fin 8) :
    rootLabelAction k (simpleInN k i) = reflectionPerm (basisRoot i) :=
  action_eq _ Sum.inr_injective _ _ (simpleUnit_hasPermutation k i)

theorem rootLabelAction_torus (u : matrixN k) (hu : u.val ∈ matrixTorus k) :
    rootLabelAction k u = 1 := by
  obtain ⟨t, ht⟩ := hu
  apply action_eq _ Sum.inr_injective
  change HasPermutation (Sum.inr : Root → Index) u.val 1
  rw [← ht]
  exact torus_hasPermutation k t.toAdd

theorem torus_le_rootLabelAction_kernel :
    (matrixTorus k).subgroupOf (matrixN k) ≤ (rootLabelAction k).ker := by
  intro u hu
  exact rootLabelAction_torus k u hu

def quotientRootLabelAction : TorusQuotient k →* Equiv.Perm Root :=
  QuotientGroup.lift ((matrixTorus k).subgroupOf (matrixN k))
    (rootLabelAction k) (torus_le_rootLabelAction_kernel k)

theorem quotientRootLabelAction_simple (i : Fin 8) :
    quotientRootLabelAction k (simpleClass k i) = reflectionPerm (basisRoot i) := by
  change rootLabelAction k (simpleInN k i) = reflectionPerm (basisRoot i)
  exact rootLabelAction_simple k i

end Feit.TypeA4PairTorusWeylRootActionR23
