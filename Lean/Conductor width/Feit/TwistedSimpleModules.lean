import Feit.TwistedBlockDimension
import Mathlib.Data.Matrix.Basis

/-!
# Actual dimensions of simple modules of split matrix algebras

Matrix units give explicit coordinate maps into any simple module. Their
injectivity follows by extracting coordinates, and simplicity gives surjectivity.
No module dimension or representation classification is an input.
-/

noncomputable section
namespace Feit.TwistedGroupAlgebra

open scoped BigOperators

section MatrixUnits
variable {K A ι : Type*} [Field K] [Ring A] [Algebra K A]
variable [DecidableEq ι] (d : ι → ℕ)
variable (E : A ≃ₐ[K] Π i, Matrix (Fin (d i)) (Fin (d i)) K)

def blockMatrixUnit (i : ι) (r c : Fin (d i)) : A :=
  E.symm (Pi.single i (Matrix.single r c 1))

@[simp] theorem blockMatrixUnit_image (i : ι) (r c : Fin (d i)) :
    E (blockMatrixUnit d E i r c) = Pi.single i (Matrix.single r c 1) :=
  E.apply_symm_apply _

theorem blockMatrixUnit_mul (i : ι) (r c s t : Fin (d i)) :
    blockMatrixUnit d E i r c * blockMatrixUnit d E i s t =
      if c = s then blockMatrixUnit d E i r t else 0 := by
  apply E.injective
  funext j
  by_cases hj : j = i
  · subst j
    by_cases h : c = s
    · subst s; simp
    · simp [h, Matrix.single_mul_single_of_ne]
  · by_cases h : c = s <;> simp [hj, h]

theorem sum_blockMatrixUnit_diag [Fintype ι] :
    (∑ i, ∑ c : Fin (d i), blockMatrixUnit d E i c c) = 1 := by
  apply E.injective
  simp only [map_sum, blockMatrixUnit_image, map_one]
  funext j
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp [Matrix.sum_single_one]
  · intro i _ hij
    simp [hij]
  · simp

theorem mul_blockMatrixUnit_diag (a : A) (i : ι) (c : Fin (d i)) :
    a * blockMatrixUnit d E i c c =
      ∑ r : Fin (d i), (E a i r c) • blockMatrixUnit d E i r c := by
  apply E.injective
  simp only [map_mul, map_sum, map_smul, blockMatrixUnit_image]
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.mul_apply, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply]
    ext r s
    by_cases hs : s = c
    · subst s; simp [Matrix.single, Matrix.mul_apply, Matrix.sum_apply]
    · simp [Matrix.single, Matrix.mul_apply, Matrix.sum_apply, Ne.symm hs]
  · simp [hj]

variable (M : Type*) [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]

def simpleCoordinateMap (i : ι) (c : Fin (d i)) (m : M) : (Fin (d i) → K) →ₗ[K] M where
  toFun v := ∑ r, v r • (blockMatrixUnit d E i r c • m)
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.smul_sum, smul_smul]

theorem extract_simpleCoordinate (i : ι) (c s : Fin (d i)) (m : M) (v : Fin (d i) → K) :
    blockMatrixUnit d E i c s • simpleCoordinateMap d E M i c m v =
      v s • (blockMatrixUnit d E i c c • m) := by
  change _ • (∑ r, v r • (blockMatrixUnit d E i r c • m)) = _
  rw [Finset.smul_sum]
  simp_rw [smul_comm (blockMatrixUnit d E i c s), ← mul_smul, blockMatrixUnit_mul]
  rw [Finset.sum_eq_single s]
  · simp
  · intro r _ hrs
    simp [Ne.symm hrs]
  · simp

theorem simpleCoordinateMap_injective (i : ι) (c : Fin (d i)) (m : M)
    (hm : blockMatrixUnit d E i c c • m ≠ 0) :
    Function.Injective (simpleCoordinateMap d E M i c m) := by
  intro v w h
  funext s
  apply smul_left_injective K hm
  have hh := congrArg (fun x : M => blockMatrixUnit d E i c s • x) h
  simpa only [extract_simpleCoordinate] using hh

theorem simpleCoordinateMap_surjective [IsSimpleModule A M]
    (i : ι) (c : Fin (d i)) (m : M) (hm : blockMatrixUnit d E i c c • m ≠ 0) :
    Function.Surjective (simpleCoordinateMap d E M i c m) := by
  intro x
  obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hm x
  change a • (blockMatrixUnit d E i c c • m) = x at ha
  rw [← mul_smul] at ha
  refine ⟨fun r => E a i r c, ?_⟩
  change (∑ r, E a i r c • (blockMatrixUnit d E i r c • m)) = x
  have h := congrArg (fun b : A => b • m) (mul_blockMatrixUnit_diag d E a i c)
  rw [Finset.sum_smul] at h
  simpa only [smul_assoc] using h.symm.trans ha

include E in
/-- Every actual simple module has coordinates of one matrix-block size. -/
theorem exists_simpleModule_coordinates [Fintype ι] [IsSimpleModule A M] :
    ∃ i : ι, Nonempty ((Fin (d i) → K) ≃ₗ[K] M) := by
  let : Nontrivial M := IsSimpleModule.nontrivial A M
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  have hex : ∃ i : ι, ∃ c : Fin (d i), blockMatrixUnit d E i c c • m ≠ 0 := by
    by_contra! h
    have hh := congrArg (fun a : A => a • m) (sum_blockMatrixUnit_diag d E)
    simp only [Finset.sum_smul, h, Finset.sum_const_zero, one_smul] at hh
    exact hm hh.symm
  obtain ⟨i, c, hc⟩ := hex
  exact ⟨i, ⟨LinearEquiv.ofBijective (simpleCoordinateMap d E M i c m)
    ⟨simpleCoordinateMap_injective d E M i c m hc,
      simpleCoordinateMap_surjective d E M i c m hc⟩⟩⟩

include E in
theorem exists_simpleModule_finrank [Fintype ι] [IsSimpleModule A M] :
    ∃ i : ι, Module.finrank K M = d i := by
  obtain ⟨i, ⟨e⟩⟩ := exists_simpleModule_coordinates d E M
  exact ⟨i, e.finrank_eq.symm.trans (Module.finrank_fin_fun (R := K))⟩

end MatrixUnits
end Feit.TwistedGroupAlgebra
