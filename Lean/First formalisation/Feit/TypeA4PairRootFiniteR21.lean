import Feit.TypeA4PairRootSystemR21
import Mathlib.Data.Int.Interval

/-! The actual norm-two roots form a finite set. The integral inverse Gram
matrix gives dual vectors on the same glued lattice. Positivity bounds every
root coordinate, yielding an injection into a finite integer box. -/
noncomputable section
open scoped BigOperators
namespace Feit.TypeA4PairRootFiniteR21
open Module TypeA4PairGlueLatticeR20 TypeA4PairGlueFormR20
open TypeA4PairE8BasisR20 TypeA4PairGlueReflectionR20 TypeA4PairE8ReflectionsR20
open TypeA4PairRootDatumR21 TypeA4PairRootSystemR21

def dualVector (i : Fin 8) : glued := basisEquiv (inverseGram i)

theorem pairingHom_dualVector (i : Fin 8) (x : glued) :
    pairingHom (dualVector i) x = basisEquiv.symm x i := by
  have h := congrArg (fun f : Module.Dual ℤ glued => f x)
    (dualBasis_eq_coroot_sum i)
  change rootBasis.dualBasis i x =
    (∑ j, inverseGram i j • datum.coroot (basisRoot j)) x at h
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  change rootBasis.dualBasis i x =
    ∑ j, inverseGram i j * pairingHom (rootBasis j) x at h
  rw [rootBasis.dualBasis_apply] at h
  change basisEquiv.symm x i =
    ∑ j, inverseGram i j * pairingHom (rootBasis j) x at h
  calc
    pairingHom (dualVector i) x =
        ∑ j, inverseGram i j * pairingHom (rootBasis j) x := by
      rw [pairingHom_symmetric, dualVector, basisEquiv_sum]
      simp only [map_sum, map_zsmul, Int.zsmul_eq_mul]
      simp only [pairingHom_symmetric x]
    _ = basisEquiv.symm x i := h.symm

theorem dualVector_norm (i : Fin 8) :
    pairingHom (dualVector i) (dualVector i) = inverseGram i i := by
  rw [pairingHom_dualVector]
  change basisEquiv.symm (basisEquiv (inverseGram i)) i = inverseGram i i
  rw [basisEquiv.symm_apply_apply]

theorem inverseGram_diag_bounds (i : Fin 8) :
    0 < inverseGram i i ∧ inverseGram i i ≤ 30 := by
  fin_cases i <;> decide

theorem pairingHom_nonneg (x : glued) : 0 ≤ pairingHom x x := by
  have hq : (0 : ℚ) ≤ (pairingHom x x : ℚ) := by
    rw [pairingHom_cast, formHom_apply]
    exact pairForm_nonneg x.val
  exact_mod_cast hq

theorem pairingHom_scaled_sub (x y : glued) (m n : ℤ) :
    pairingHom (m • x - n • y) (m • x - n • y) =
      m * m * pairingHom x x - 2 * m * n * pairingHom x y +
        n * n * pairingHom y y := by
  simp only [map_sub, map_zsmul, Int.zsmul_eq_mul]
  rw [pairingHom_symmetric (m • x - n • y) x,
    pairingHom_symmetric (m • x - n • y) y]
  simp only [map_sub, map_zsmul, Int.zsmul_eq_mul]
  rw [pairingHom_symmetric y x]
  ring

theorem root_coordinate_sq_le (r : Root) (i : Fin 8) :
    basisEquiv.symm r.val i * basisEquiv.symm r.val i ≤ 2 * inverseGram i i := by
  let a : ℤ := basisEquiv.symm r.val i
  let d : ℤ := inverseGram i i
  have hxy : pairingHom r.val (dualVector i) = a := by
    rw [pairingHom_symmetric, pairingHom_dualVector]
  have hyy : pairingHom (dualVector i) (dualVector i) = d := dualVector_norm i
  have hxx : pairingHom r.val r.val = 2 := pairingHom_self r.val r.property
  have hn := pairingHom_nonneg (d • r.val - a • dualVector i)
  rw [pairingHom_scaled_sub, hxx, hxy, hyy] at hn
  have he : d * d * 2 - 2 * d * a * a + a * a * d =
      d * (2 * d - a * a) := by ring
  rw [he] at hn
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left
    (inverseGram_diag_bounds i).1).mp hn)

theorem root_coordinate_bounds (r : Root) (i : Fin 8) :
    -8 ≤ basisEquiv.symm r.val i ∧ basisEquiv.symm r.val i ≤ 8 := by
  have hsq := root_coordinate_sq_le r i
  have hd := (inverseGram_diag_bounds i).2
  constructor <;> nlinarith [sq_nonneg (basisEquiv.symm r.val i + 8),
    sq_nonneg (basisEquiv.symm r.val i - 8)]

def rootCoordinates (r : Root) : Fin 8 → Set.Icc (-8 : ℤ) 8 :=
  fun i => ⟨basisEquiv.symm r.val i, root_coordinate_bounds r i⟩

theorem rootCoordinates_injective : Function.Injective rootCoordinates := by
  intro r s h
  apply Subtype.ext
  apply basisEquiv.symm.injective
  funext i
  exact congrArg (fun z : Set.Icc (-8 : ℤ) 8 => z.val) (congrFun h i)

theorem finite_root : Finite Root :=
  Finite.of_injective rootCoordinates rootCoordinates_injective

end Feit.TypeA4PairRootFiniteR21
