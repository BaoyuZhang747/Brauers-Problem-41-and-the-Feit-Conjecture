import Feit.E8OriginalPinnedRootDatumStatementR57
import Feit.TypeA4LatticeRationalFormR20

/-! The original coroot evaluation is compared with the literal SL5
cocharacter pairing, on every affine test algebra. The SAME original
root-first pairing is explicitly identified with the normalized pairForm.
This normalization is part of the precise actual-model dictionary; it
is not inferred from root-set equality. No H root datum, isogeny, source
inhabitant or Frobenius/family application is asserted here. -/
noncomputable section
set_option Elab.async false
open CategoryTheory AlgebraicGeometry Opposite
open scoped BigOperators CategoryTheory.MonObj CategoryTheory.Obj
namespace Feit.E8OriginalCorootCoordinatesR57
open AlgebraicSchemeActionR8 E8A4PairCentralIsogenyStatementR57
open E8OriginalPinnedRootDatumStatementR57
open TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeADiagonalLatticesR8 TypeA4LatticeRationalFormR20

private theorem form_root_coroot (x : Character (Fin 5)) (i j : Fin 5) :
    form (root (Fin 5) i j) x =
      (TypeADiagonalLatticesR8.pairing (Fin 5) x (coroot (Fin 5) i j) : ℚ) := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (constant (Fin 5)).range x
  change form (classOf (Fin 5) (Pi.single i 1 - Pi.single j 1))
      (classOf (Fin 5) v) =
    (TypeADiagonalLatticesR8.pairing (Fin 5) (classOf (Fin 5) v)
      (coroot (Fin 5) i j) : ℚ)
  rw [form_classOf, pairing_coroot]
  simp [Pi.single_apply, sub_mul, Finset.sum_sub_distrib]

variable (K : Type) [Field K]
  (Galg D : Grp (Over (Spec (CommRingCat.of K)))) (j : D ⟶ Galg)
  (L : AddSubgroup WeightPair) (coordinates : TorusCoordinates K L D)
  (roots : Set L) (pairing : L → L → ℤ)
  {G : Type} [Group G] (eG : (base K ⟶ Galg.X) ≃* G)
  (U : L → Subgroup G)
  (source : OriginalPinnedRootMaps K Galg D j L coordinates roots pairing eG U)
  (hpairing : ∀ (r : {x : L // x ∈ roots}) (x : L),
    (pairing r.val x : ℚ) = pairForm r.val.val x.val)

include hpairing in
/-- The original left-factor coroot has exactly the literal SL5 exponent,
for the same original root and every character/test algebra. -/
theorem original_left_coroot_evaluation
    (r : {x : L // x ∈ roots}) (i k : Fin 5)
    (hr : r.val.val = (root (Fin 5) i k, 0))
    (A : CommAlgCat K) (a : Aˣ) (x : L) :
    ((coordinates.evaluation A (source.corootMap r A a)).toAdd x).toMul =
      a ^ TypeADiagonalLatticesR8.pairing (Fin 5) x.val.1 (coroot (Fin 5) i k) := by
  have hq := hpairing r x
  rw [hr] at hq
  have he : pairing r.val x =
      TypeADiagonalLatticesR8.pairing (Fin 5) x.val.1 (coroot (Fin 5) i k) := by
    apply Int.cast_injective (α := ℚ)
    exact hq.trans (by simpa [pairForm] using form_root_coroot x.val.1 i k)
  rw [source.coroot_evaluation, he]

include hpairing in
/-- The same comparison on the right factor, without changing the
original point/model or choosing another coroot map. -/
theorem original_right_coroot_evaluation
    (r : {x : L // x ∈ roots}) (i k : Fin 5)
    (hr : r.val.val = (0, root (Fin 5) i k))
    (A : CommAlgCat K) (a : Aˣ) (x : L) :
    ((coordinates.evaluation A (source.corootMap r A a)).toAdd x).toMul =
      a ^ TypeADiagonalLatticesR8.pairing (Fin 5) x.val.2 (coroot (Fin 5) i k) := by
  have hq := hpairing r x
  rw [hr] at hq
  have he : pairing r.val x =
      TypeADiagonalLatticesR8.pairing (Fin 5) x.val.2 (coroot (Fin 5) i k) := by
    apply Int.cast_injective (α := ℚ)
    exact hq.trans (by simpa [pairForm] using form_root_coroot x.val.2 i k)
  rw [source.coroot_evaluation, he]

end Feit.E8OriginalCorootCoordinatesR57
