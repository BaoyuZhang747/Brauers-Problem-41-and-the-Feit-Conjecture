import Feit.TypeA4PairTorusMatricesR21
import Feit.TypeA4PairWeylUnitPowersR21

/-! The original integral coroot pairing defines actual lattice-torus
characters. The same simple-root unit square equals this coroot at -1,
including in characteristic two. No torus comparison is supplied. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairCorootTorusR21
open TypeA4PairGlueLatticeR20 TypeA4PairGlueReflectionR20 TypeA4PairRootDatumR21
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootColumnsR21
open TypeA4PairTorusMatricesR21 TypeA4PairRankOneStringsR21
open TypeA4PairSignedWeylActionR21 TypeA4PairWeylUnitPowersR21

attribute [local instance] rootFintype

variable (k : Type*) [CommRing k]

def corootPoint (r : Root) (a : kˣ) : glued →+ Additive kˣ where
  toFun x := Additive.ofMul (a ^ pairingHom r.val x)
  map_zero' := by simp
  map_add' x y := by
    change a ^ pairingHom r.val (x + y) =
      a ^ pairingHom r.val x * a ^ pairingHom r.val y
    rw [map_add, zpow_add]

theorem corootPoint_apply (r : Root) (a : kˣ) (x : glued) :
    (corootPoint k r a x).toMul = a ^ pairingHom r.val x := rfl

theorem corootPoint_one (r : Root) : corootPoint k r 1 = 0 := by
  ext x
  simp [corootPoint]

theorem corootPoint_mul (r : Root) (a b : kˣ) :
    corootPoint k r (a * b) = corootPoint k r a + corootPoint k r b := by
  apply AddMonoidHom.ext
  intro x
  change (a * b) ^ pairingHom r.val x =
    a ^ pairingHom r.val x * b ^ pairingHom r.val x
  exact mul_zpow a b _

def corootUnit (r : Root) (a : kˣ) : (Matrix Index Index k)ˣ :=
  torusUnit k (corootPoint k r a)

theorem corootUnit_mul (r : Root) (a b : kˣ) :
    corootUnit k r (a * b) = corootUnit k r a * corootUnit k r b := by
  unfold corootUnit
  rw [corootPoint_mul, torusUnit_add]

theorem corootPoint_negOne_root_value (r s : Root) :
    (corootPoint k r (-1) s.val).toMul.val =
      if pairingHom r.val s.val % 2 = 1 then -1 else 1 := by
  rcases pairing_cases r s with hp | hp | hp | hp | hp <;>
    simp [corootPoint, hp]

theorem simpleUnit_sq_coroot (i : Fin 8) :
    simpleUnit k i ^ 2 = corootUnit k (basisRoot i) (-1) := by
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro a
  rcases a with j | s
  · have h := simpleUnit_sq_cartan k i j
    simpa [cartanVector, Matrix.mulVecLin_apply, corootUnit,
      torusUnit_val, Matrix.diagonal_mulVec_single, weight] using h
  · have h := simpleUnit_sq_root k i s
    by_cases hp : pairingHom (basisRoot i).val s.val % 2 = 1
    · have hneg : -rootVector k s = (Pi.single (.inr s) (-1 : k) : Index → k) := by
        ext a
        by_cases ha : a = .inr s
        · subst a; simp [rootVector]
        · simp [rootVector, Pi.single_apply, ha, eq_comm]
      rw [if_pos hp, hneg] at h
      simpa [rootVector, Matrix.mulVecLin_apply, corootUnit,
        torusUnit_val, Matrix.diagonal_mulVec_single, weight,
        corootPoint_negOne_root_value, hp] using h
    · simpa [rootVector, Matrix.mulVecLin_apply, corootUnit,
        torusUnit_val, Matrix.diagonal_mulVec_single, weight,
        corootPoint_negOne_root_value, hp] using h

end Feit.TypeA4PairCorootTorusR21
