import Feit.E7LatticeGenerators
import Mathlib.LinearAlgebra.Matrix.Cartan
import Mathlib.LinearAlgebra.Basis.Defs

/-! Actual integer bases and their standard Cartan matrices. Our E7 coordinates
are scaled by two, hence their Euclidean Gram matrix is four times E7.
The A7 basis consists of successive coordinate differences. The inclusion
is literal coordinate doubling; its index was proved independently by parity.
No algebraic-group construction or root-datum isogeny is assumed here. -/

noncomputable section
namespace Feit.E7CoordinateLattice
open scoped BigOperators
open Module

def coordinateLinearMap : (Fin 7 → ℤ) →ₗ[ℤ] e7 where
  toFun := combination
  map_add' c d := by simp [combination, add_smul, Finset.sum_add_distrib]
  map_smul' z c := by simp [combination, Finset.smul_sum, smul_smul]

def coordinateEquiv : (Fin 7 → ℤ) ≃ₗ[ℤ] e7 :=
  LinearEquiv.ofBijective coordinateLinearMap
    ⟨combination_injective, combination_surjective⟩

def simpleBasis : Basis (Fin 7) ℤ e7 := Basis.ofEquivFun coordinateEquiv.symm

@[simp] theorem simpleBasis_apply (i : Fin 7) : simpleBasis i = simpleRoot i := by
  classical
  simp only [simpleBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change combination (Pi.single i 1) = simpleRoot i
  simp [combination, Pi.single_apply]

theorem coordinateCartan_eq_standard : coordinateCartan = CartanMatrix.E₇ := rfl

theorem coordinateCartan_det : coordinateCartan.det = 2 := CartanMatrix.E₇_det

theorem simple_gram_standard (i j : Fin 7) :
    (∑ k, simpleVector i k * simpleVector j k) = 4 * CartanMatrix.E₇ i j :=
  simple_gram i j

theorem basis_gram_standard (i j : Fin 7) :
    (∑ k, (simpleBasis i).1 k * (simpleBasis j).1 k) = 4 * CartanMatrix.E₇ i j := by
  simp only [simpleBasis_apply]
  exact simple_gram_standard i j

def aSimpleVector : Fin 7 → Vector :=
  ![![1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 1, -1, 0, 0, 0, 0, 0],
    ![0, 0, 1, -1, 0, 0, 0, 0],
    ![0, 0, 0, 1, -1, 0, 0, 0],
    ![0, 0, 0, 0, 1, -1, 0, 0],
    ![0, 0, 0, 0, 0, 1, -1, 0],
    ![0, 0, 0, 0, 0, 0, 1, -1]]

theorem aSimpleVector_mem (i : Fin 7) : aSimpleVector i ∈ a7 := by
  change ∑ j, aSimpleVector i j = 0
  fin_cases i <;> decide

def aSimpleRoot (i : Fin 7) : a7 := ⟨aSimpleVector i, aSimpleVector_mem i⟩

def aCombination (c : Fin 7 → ℤ) : a7 := ∑ i, c i • aSimpleRoot i

@[simp] theorem aCombination_apply (c : Fin 7 → ℤ) (j : Fin 8) :
    (aCombination c).1 j = ∑ i, c i * aSimpleVector i j := by
  simp [aCombination, aSimpleRoot]

theorem aCombination_injective : Function.Injective aCombination := by
  intro c d h
  have hi (j : Fin 8) := congrArg (fun v : a7 => v.1 j) h
  simp only [aCombination_apply] at hi
  have h0 := hi ⟨0, by decide⟩
  have h1 := hi ⟨1, by decide⟩
  have h2 := hi ⟨2, by decide⟩
  have h3 := hi ⟨3, by decide⟩
  have h4 := hi ⟨4, by decide⟩
  have h5 := hi ⟨5, by decide⟩
  have h6 := hi ⟨6, by decide⟩
  norm_num [aSimpleVector, Fin.sum_univ_succ, Fin.succ] at h0 h1 h2 h3 h4 h5 h6
  change c 0 = d 0 at h0
  change -c 0 + c 1 = -d 0 + d 1 at h1
  change -c 1 + c 2 = -d 1 + d 2 at h2
  change -c 2 + c 3 = -d 2 + d 3 at h3
  change -c 3 + c 4 = -d 3 + d 4 at h4
  change -c 4 + c 5 = -d 4 + d 5 at h5
  change -c 5 + c 6 = -d 5 + d 6 at h6
  funext i
  fin_cases i
  all_goals first | change c 0 = d 0 | change c 1 = d 1 | change c 2 = d 2 |
    change c 3 = d 3 | change c 4 = d 4 | change c 5 = d 5 | change c 6 = d 6
  all_goals omega

theorem aCombination_surjective : Function.Surjective aCombination := by
  intro v
  have hs := v.2
  change ∑ i, v.1 i = 0 at hs
  let c : Fin 7 → ℤ :=
    ![v.1 ⟨0, by decide⟩,
      v.1 ⟨0, by decide⟩ + v.1 ⟨1, by decide⟩,
      v.1 ⟨0, by decide⟩ + v.1 ⟨1, by decide⟩ + v.1 ⟨2, by decide⟩,
      v.1 ⟨0, by decide⟩ + v.1 ⟨1, by decide⟩ + v.1 ⟨2, by decide⟩ + v.1 ⟨3, by decide⟩,
      v.1 ⟨0, by decide⟩ + v.1 ⟨1, by decide⟩ + v.1 ⟨2, by decide⟩ + v.1 ⟨3, by decide⟩ + v.1 ⟨4, by decide⟩,
      v.1 ⟨0, by decide⟩ + v.1 ⟨1, by decide⟩ + v.1 ⟨2, by decide⟩ + v.1 ⟨3, by decide⟩ + v.1 ⟨4, by decide⟩ + v.1 ⟨5, by decide⟩,
      v.1 ⟨0, by decide⟩ + v.1 ⟨1, by decide⟩ + v.1 ⟨2, by decide⟩ + v.1 ⟨3, by decide⟩ + v.1 ⟨4, by decide⟩ + v.1 ⟨5, by decide⟩ + v.1 ⟨6, by decide⟩]
  refine ⟨c, ?_⟩
  apply Subtype.ext
  funext j
  rw [aCombination_apply]
  fin_cases j <;> norm_num [c, aSimpleVector, Fin.sum_univ_succ, Fin.succ] at * <;> linarith

def aCoordinateLinearMap : (Fin 7 → ℤ) →ₗ[ℤ] a7 where
  toFun := aCombination
  map_add' c d := by simp [aCombination, add_smul, Finset.sum_add_distrib]
  map_smul' z c := by simp [aCombination, Finset.smul_sum, smul_smul]

def aCoordinateEquiv : (Fin 7 → ℤ) ≃ₗ[ℤ] a7 :=
  LinearEquiv.ofBijective aCoordinateLinearMap
    ⟨aCombination_injective, aCombination_surjective⟩

def aSimpleBasis : Basis (Fin 7) ℤ a7 := Basis.ofEquivFun aCoordinateEquiv.symm

@[simp] theorem aSimpleBasis_apply (i : Fin 7) : aSimpleBasis i = aSimpleRoot i := by
  classical
  simp only [aSimpleBasis, Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  change aCombination (Pi.single i 1) = aSimpleRoot i
  simp [aCombination, Pi.single_apply]

theorem aSimple_gram (i j : Fin 7) :
    (∑ k, aSimpleVector i k * aSimpleVector j k) = CartanMatrix.A 7 i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem included_aSimple_gram (i j : Fin 7) :
    (∑ k, (inclusion (aSimpleRoot i)).1 k * (inclusion (aSimpleRoot j)).1 k) =
      4 * CartanMatrix.A 7 i j := by
  change (∑ k, (2 * aSimpleVector i k) * (2 * aSimpleVector j k)) = _
  simp_rw [show ∀ x y : ℤ, (2 * x) * (2 * y) = 4 * (x * y) by intros; ring]
  rw [← Finset.mul_sum, aSimple_gram]

end Feit.E7CoordinateLattice
