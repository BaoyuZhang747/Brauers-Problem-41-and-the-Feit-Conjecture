import Feit.MatrixProductSimpleActionR27

/-! Restrict the same matrix-product automorphism to an actual fixed block.
The restriction and its support identity are derived from the fixed central
idempotent, not supplied as a new action or compatibility premise. -/
noncomputable section
namespace Feit.MatrixProductStableBlockR30
open Feit.StandardMatrixProductCornerR2

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] (i : ι)

theorem single_one_mul (X : MatrixProduct (K := K) n) :
    Pi.single i (1 : Matrix (n i) (n i) K) * X = Pi.single i (X i) := by
  funext a
  by_cases h : a = i
  · subst a; simp
  · simp [h, Ne.symm h]

theorem single_mul (M N : Matrix (n i) (n i) K) :
    Pi.single i (M * N) = (Pi.single i M : MatrixProduct n) * Pi.single i N := by
  funext a
  by_cases h : a = i
  · subst a; simp
  · simp [h, Ne.symm h]

theorem single_add (M N : Matrix (n i) (n i) K) :
    Pi.single i (M + N) = (Pi.single i M : MatrixProduct n) + Pi.single i N := by
  funext a
  by_cases h : a = i
  · subst a; simp
  · simp [h, Ne.symm h]

theorem single_smul (r : K) (M : Matrix (n i) (n i) K) :
    Pi.single i (r • M) = r • (Pi.single i M : MatrixProduct n) := by
  funext a
  by_cases h : a = i
  · subst a; simp
  · simp [h, Ne.symm h]

variable (theta : MatrixProduct (K := K) n ≃ₐ[K] MatrixProduct (K := K) n)
  (hfixed : theta (Pi.single i (1 : Matrix (n i) (n i) K)) = Pi.single i 1)

include hfixed in
theorem image_single (M : Matrix (n i) (n i) K) :
    theta (Pi.single i M) = Pi.single i (theta (Pi.single i M) i) := by
  have h : (Pi.single i (1 : Matrix (n i) (n i) K) : MatrixProduct (K := K) n) * Pi.single i M = Pi.single i M := by
    rw [single_one_mul]; simp
  have ht := congrArg theta h
  rw [map_mul, hfixed, single_one_mul] at ht
  exact ht.symm

include hfixed in
theorem inverse_fixed :
    theta.symm (Pi.single i (1 : Matrix (n i) (n i) K)) = Pi.single i 1 := by
  apply theta.injective
  rw [theta.apply_symm_apply, hfixed]

def blockAutomorphism : Matrix (n i) (n i) K ≃ₐ[K] Matrix (n i) (n i) K where
  toFun M := theta (Pi.single i M) i
  invFun M := theta.symm (Pi.single i M) i
  left_inv M := by
    change theta.symm (Pi.single i (theta (Pi.single i M) i)) i = M
    rw [← image_single n i theta hfixed M, theta.symm_apply_apply, Pi.single_eq_same]
  right_inv M := by
    change theta (Pi.single i (theta.symm (Pi.single i M) i)) i = M
    rw [← image_single n i theta.symm (inverse_fixed n i theta hfixed) M,
      theta.apply_symm_apply, Pi.single_eq_same]
  map_mul' M N := by
    rw [single_mul, map_mul]
    rfl
  map_add' M N := by
    rw [single_add, map_add]
    rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, single_smul, map_smul, hfixed]
    simp [Algebra.algebraMap_eq_smul_one]

theorem blockAutomorphism_single (M : Matrix (n i) (n i) K) :
    theta (Pi.single i M) = Pi.single i (blockAutomorphism n i theta hfixed M) :=
  image_single n i theta hfixed M

end Feit.MatrixProductStableBlockR30
