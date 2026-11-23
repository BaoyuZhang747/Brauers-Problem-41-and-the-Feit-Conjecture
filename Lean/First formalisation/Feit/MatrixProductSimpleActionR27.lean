import Feit.MatrixComponentCharacterProjectorR19
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Every nonzero simple linear action of a literal finite product of full
matrix algebras is one of its column actions. Matrix-unit calculations construct
the equivalence; no commutant, decomposition or finite dimension is assumed. -/
noncomputable section
namespace Feit.MatrixProductSimpleActionR27
open Feit.StandardMatrixProductCornerR2 Feit.MatrixProductConstituentRangesR2
open scoped BigOperators Matrix

variable {K : Type*} [Field K]

def IsSimpleAction {A V : Type*} [Ring A] [Algebra K A]
    [AddCommGroup V] [Module K V] (ρ : A →ₐ[K] Module.End K V) : Prop :=
  ∀ P : Submodule K V, (∀ a v, v ∈ P → ρ a v ∈ P) → P = ⊥ ∨ P = ⊤

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]

theorem matrixUnit_mul_same (i : ι) (a b c d : n i) :
    matrixUnit (K := K) n i a b * matrixUnit n i c d =
      if b = c then matrixUnit n i a d else 0 := by
  by_cases h : b = c
  · subst c
    funext z
    by_cases hz : z = i
    · subst z
      simp [matrixUnit]
    · simp [matrixUnit, hz, Ne.symm hz]
  · funext z
    by_cases hz : z = i
    · subst z
      simp [matrixUnit, h, Matrix.single_mul_single_of_ne]
    · simp [matrixUnit, hz, Ne.symm hz, h]

theorem mul_matrixUnit (A : MatrixProduct (K := K) n) (i : ι) (a j : n i) :
    A * matrixUnit n i a j = ∑ b : n i, A i b a • matrixUnit n i b j := by
  funext z
  by_cases hz : z = i
  · subst z
    ext r s
    by_cases hs : s = j
    · subst s
      simp [matrixUnit, Matrix.mul_apply, Matrix.single, Finset.sum_apply,
        Matrix.sum_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    · simp [matrixUnit, Matrix.mul_apply, Matrix.single, Finset.sum_apply,
        Matrix.sum_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, hs, Ne.symm hs]
  · simp [matrixUnit, hz, Ne.symm hz]

variable {V : Type*} [AddCommGroup V] [Module K V]
  (ρ : MatrixProduct (K := K) n →ₐ[K] Module.End K V)

theorem action_mul (a b : MatrixProduct (K := K) n) (v : V) :
    ρ (a * b) v = ρ a (ρ b v) := by rw [map_mul]; rfl

def columnMap (i : ι) (j : n i) (v : V) : (n i → K) →ₗ[K] V where
  toFun x := ∑ a : n i, x a • ρ (matrixUnit n i a j) v
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum, smul_smul]

theorem columnMap_apply (i : ι) (j : n i) (v : V) (x : n i → K) :
    columnMap n ρ i j v x = ∑ a : n i, x a • ρ (matrixUnit n i a j) v := rfl

theorem columnMap_single (i : ι) (j : n i) (v : V) :
    columnMap n ρ i j v (Pi.single j 1) = ρ (matrixUnit n i j j) v := by
  simp [columnMap]

theorem columnMap_covariance (i : ι) (j : n i) (v : V)
    (A : MatrixProduct (K := K) n) (x : n i → K) :
    columnMap n ρ i j v (A i *ᵥ x) = ρ A (columnMap n ρ i j v x) := by
  simp only [columnMap_apply, map_sum, map_smul]
  simp_rw [← action_mul, mul_matrixUnit, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  congr 1
  funext a
  congr 1
  funext b
  rw [mul_comm]

theorem compress_columnMap (i : ι) (j a : n i) (v : V) (x : n i → K) :
    ρ (matrixUnit n i j a) (columnMap n ρ i j v x) =
      x a • ρ (matrixUnit n i j j) v := by
  rw [columnMap_apply, map_sum]
  simp_rw [map_smul, ← action_mul, matrixUnit_mul_same]
  have hterm (b : n i) :
      x b • ρ (if a = b then matrixUnit n i j j else 0) v =
        if b = a then x a • ρ (matrixUnit n i j j) v else 0 := by
    by_cases h : b = a
    · subst b; simp
    · simp [h, Ne.symm h]
  simp_rw [hterm]
  simp

theorem columnMap_injective (i : ι) (j : n i) (v : V)
    (hv : ρ (matrixUnit n i j j) v ≠ 0) :
    Function.Injective (columnMap n ρ i j v) := by
  intro x y hxy
  funext a
  have h := congrArg (ρ (matrixUnit n i j a)) hxy
  rw [compress_columnMap, compress_columnMap] at h
  have hz : (x a - y a) • ρ (matrixUnit n i j j) v = 0 := by
    rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)

theorem columnMap_surjective (hρ : IsSimpleAction ρ) (i : ι) (j : n i) (v : V)
    (hv : ρ (matrixUnit n i j j) v ≠ 0) :
    Function.Surjective (columnMap n ρ i j v) := by
  have hinv : ∀ A w, w ∈ LinearMap.range (columnMap n ρ i j v) →
      ρ A w ∈ LinearMap.range (columnMap n ρ i j v) := by
    rintro A w ⟨x, rfl⟩
    exact ⟨A i *ᵥ x, columnMap_covariance n ρ i j v A x⟩
  rcases hρ (LinearMap.range (columnMap n ρ i j v)) hinv with hbot | htop
  · have hm : columnMap n ρ i j v (Pi.single j 1) ∈
        LinearMap.range (columnMap n ρ i j v) := ⟨_, rfl⟩
    rw [hbot, Submodule.mem_bot, columnMap_single] at hm
    exact False.elim (hv hm)
  · exact LinearMap.range_eq_top.mp htop

theorem exists_diagonal_nonzero [Nontrivial V] :
    ∃ (i : ι) (j : n i) (v : V), ρ (matrixUnit n i j j) v ≠ 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  by_contra h
  push_neg at h
  have he : (1 : MatrixProduct (K := K) n) =
      ∑ i, ∑ j : n i, matrixUnit n i j j := by
    simpa only [matrixUnit, standardIdempotent, diagonalUnit] using
      (sum_standardIdempotent (K := K) n).symm
  have hz : v = 0 := by
    calc
      v = ρ 1 v := by simp
      _ = (ρ (∑ i, ∑ j : n i, matrixUnit n i j j)) v := by rw [he]
      _ = 0 := by simp [map_sum, LinearMap.sum_apply, h]
  exact hv hz

theorem exists_column_equivalence [Nontrivial V] (hρ : IsSimpleAction ρ) :
    ∃ (i : ι) (e : (n i → K) ≃ₗ[K] V),
      ∀ A x, e (A i *ᵥ x) = ρ A (e x) := by
  obtain ⟨i, j, v, hv⟩ := exists_diagonal_nonzero n ρ
  let e := LinearEquiv.ofBijective (columnMap n ρ i j v)
    ⟨columnMap_injective n ρ i j v hv, columnMap_surjective n ρ hρ i j v hv⟩
  exact ⟨i, e, columnMap_covariance n ρ i j v⟩

theorem column_label_unique [Nontrivial V] (i k : ι)
    (e : (n i → K) ≃ₗ[K] V) (f : (n k → K) ≃ₗ[K] V)
    (he : ∀ A x, e (A i *ᵥ x) = ρ A (e x))
    (hf : ∀ A x, f (A k *ᵥ x) = ρ A (f x)) : i = k := by
  by_contra hik
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let z : MatrixProduct (K := K) n := Pi.single i 1
  have hi : ρ z v = v := by
    have hh := he z (e.symm v)
    simpa [z] using hh.symm
  have hk : ρ z v = 0 := by
    have hh := hf z (f.symm v)
    simpa [z, Ne.symm hik] using hh.symm
  exact hv (hi.symm.trans hk)

theorem existsUnique_column_equivalence [Nontrivial V] (hρ : IsSimpleAction ρ) :
    ∃! i : ι, ∃ e : (n i → K) ≃ₗ[K] V,
      ∀ A x, e (A i *ᵥ x) = ρ A (e x) := by
  obtain ⟨i, e, he⟩ := exists_column_equivalence n ρ hρ
  refine ⟨i, ⟨e, he⟩, ?_⟩
  rintro k ⟨f, hf⟩
  exact column_label_unique n ρ k i f e hf he

end Feit.MatrixProductSimpleActionR27
