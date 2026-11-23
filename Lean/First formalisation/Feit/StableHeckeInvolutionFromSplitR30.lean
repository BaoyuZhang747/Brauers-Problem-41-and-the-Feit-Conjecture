import Feit.SplitCrossedStableBlockR30
import Feit.StableHeckeInvolutionInputR29

/-! The original stable-Hecke interface is a consequence of the independently
supplied whole crossed algebra and its split decomposition. Its fixed rational
idempotent is transported through the same scalar extension before selecting
the matrix factor. No normalized implementer is a premise. -/
noncomputable section
open scoped TensorProduct
namespace Feit.StableHeckeInvolutionFromSplitR30
open Feit.StandardMatrixProductCornerR2 Feit.RationalMatrixBaseChangeR2
open Feit.StableHeckeInvolutionInputR29

variable (k : Type*) [Field k] [CharZero k]
  {A B ι κ : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra k B]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (n : ι → Type*) [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  [∀ i, Nonempty (n i)]
  (d : κ → Type*) [∀ a, Fintype (d a)] [∀ a, DecidableEq (d a)]
  [∀ a, Nonempty (d a)]
  (eA : A ≃ₐ[ℚ] MatrixProduct (K := ℚ) n) (theta : A ≃ₐ[ℚ] A)

theorem input_of_split_crossed
    (eta : MatrixProduct (K := k) n →ₐ[k] B) (heta : Function.Injective eta)
    (j : Bˣ) (hj : j ^ 2 = 1)
    (hcross : ∀ x, (j : B) * eta x * j.inv = eta (scalarDiagram k n eA theta x))
    (hspan : ∀ b : B, ∃ x y, b = eta x + eta y * (j : B))
    (Phi : B ≃ₐ[k] MatrixProduct (K := k) d) :
    StableHeckeInvolutionInputR29.Input k n eA theta := by
  intro i hi
  have hbase : splitBaseChange k n eA
      (1 ⊗ₜ[ℚ] eA.symm (Pi.single i (1 : Matrix (n i) (n i) ℚ))) =
      Pi.single i (1 : Matrix (n i) (n i) k) := by
    funext a
    rw [splitBaseChange_tmul, eA.apply_symm_apply, one_smul]
    by_cases h : a = i
    · subst a; simp
    · simp [h, Ne.symm h]
  have hfixed : scalarDiagram k n eA theta
      (Pi.single i (1 : Matrix (n i) (n i) k)) = Pi.single i 1 := by
    rw [← hbase, scalarDiagram_tmul, hi]
  exact SplitCrossedStableBlockR30.exists_normalized_block n d
    (scalarDiagram k n eA theta) eta heta j hj hcross hspan Phi i hfixed

end Feit.StableHeckeInvolutionFromSplitR30
