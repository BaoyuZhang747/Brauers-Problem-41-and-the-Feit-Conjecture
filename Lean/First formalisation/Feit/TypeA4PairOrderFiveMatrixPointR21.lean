import Feit.TypeA4PairTorusMatricesR21
import Feit.TypeA4PairRootColumnsR21
import Feit.TypeA4PairOrderFivePointR20

/-! The SAME order-five lattice-torus point is an actual matrix unit of
order five. Its fixed root-labelled coordinate vectors are exactly the two
original A4 root sets. This is a matrix statement, not a group-centralizer
or finite-E8 identification. -/
noncomputable section
open scoped Classical
namespace Feit.TypeA4PairOrderFiveMatrixPointR21
open TypeA4PairGlueLatticeR20 TypeA4PairRootDatumR21 TypeADiagonalLatticesR8
open TypeA4PairIntegralRootMatricesR21 TypeA4PairRootColumnsR21
open TypeA4PairTorusMatricesR21 TypeA4PairOrderFivePointR20

attribute [local instance] rootFintype

theorem torusUnit_order (k : Type*) [CommRing k] (t : glued →+ Additive kˣ) :
    orderOf (torusUnit k t) = addOrderOf t := by
  have h := orderOf_injective (torusHom k) (torusHom_injective k)
    (Multiplicative.ofAdd t)
  exact h

variable (k : Type*) [Field k]

theorem torus_rootVector (t : glued →+ Additive kˣ) (r : Root) :
    (torusUnit k t).val.mulVecLin (rootVector k r) =
      (t r.val).toMul.val • rootVector k r := by
  rw [Matrix.mulVecLin_apply, torusUnit_val, rootVector, Matrix.diagonal_mulVec_single]
  ext a
  by_cases h : a = .inr r
  · subst a
    simp [weight, rootVector]
  · simp [rootVector, Pi.single_apply, h, eq_comm]

theorem torus_fixed_rootVector_iff (t : glued →+ Additive kˣ) (r : Root) :
    (torusUnit k t).val.mulVecLin (rootVector k r) = rootVector k r ↔
      (t r.val).toMul = 1 := by
  rw [torus_rootVector]
  constructor
  · intro h
    apply Units.ext
    have hv := congrFun h (.inr r)
    simpa [rootVector] using hv
  · intro h
    rw [h, Units.val_one, one_smul]

variable {k} {ζ : kˣ} (hζ : IsPrimitiveRoot ζ 5)

def matrixPoint : (Matrix Index Index k)ˣ := torusUnit k (point hζ)

theorem matrixPoint_order : orderOf (matrixPoint hζ) = 5 := by
  exact (torusUnit_order k (point hζ)).trans (point_order hζ)

theorem matrixPoint_fifth_power : matrixPoint hζ ^ 5 = 1 := by
  rw [← matrixPoint_order hζ]
  exact pow_orderOf_eq_one _

theorem matrixPoint_ne_one : matrixPoint hζ ≠ 1 := by
  intro h
  have ho := matrixPoint_order hζ
  rw [h, orderOf_one] at ho
  omega

theorem matrixPoint_fixed_rootVector_iff (r : Root) :
    (matrixPoint hζ).val.mulVecLin (rootVector k r) = rootVector k r ↔
      TypeA4PairKernelRootsR20.rootResidue r.val = 0 := by
  rw [matrixPoint, torus_fixed_rootVector_iff, point_unit_eq_one_iff]

theorem matrixPoint_fixed_root_labels (r : Root) :
    (matrixPoint hζ).val.mulVecLin (rootVector k r) = rootVector k r ↔
      (∃ i j : Fin 5, i ≠ j ∧ r.val.val = (root (Fin 5) i j, 0)) ∨
        (∃ i j : Fin 5, i ≠ j ∧ r.val.val = (0, root (Fin 5) i j)) := by
  rw [matrixPoint, torus_fixed_rootVector_iff]
  constructor
  · intro h
    exact (annihilated_roots hζ r.val).mp ⟨h, r.property⟩
  · intro h
    exact ((annihilated_roots hζ r.val).mpr h).1

end Feit.TypeA4PairOrderFiveMatrixPointR21
