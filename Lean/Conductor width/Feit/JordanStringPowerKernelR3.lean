import Feit.JordanStringMatricesR2
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Actual kernels of powers of the truncated Jordan shift. The kernel is
identified with its free final coordinates, not supplied as a Jordan-type
assumption. These formulas hold over every field, including characteristic two. -/

noncomputable section
namespace Feit.JordanStringPowerKernelR3
open JordanStringMatricesR2
open scoped Matrix

variable (K : Type*) [Field K]

theorem translation_mulVec_of_le (d k : ℕ) (v : Fin d → K) (i : Fin d)
    (hki : k ≤ i.val) :
    (translation K d k *ᵥ v) i = v ⟨i.val - k, by omega⟩ := by
  let j : Fin d := ⟨i.val - k, by omega⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single j]
  · simp [translation, j, Nat.sub_add_cancel hki]
  · intro l hlj
    have hl : i.val ≠ l.val + k := by
      intro hl
      apply hlj
      apply Fin.ext
      dsimp [j]
      omega
    simp [translation, hl]

theorem translation_mulVec_of_lt (d k : ℕ) (v : Fin d → K) (i : Fin d)
    (hik : i.val < k) : (translation K d k *ᵥ v) i = 0 := by
  change (∑ j : Fin d, translation K d k i j * v j) = 0
  apply Finset.sum_eq_zero
  intro j _
  have hij : i.val ≠ j.val + k := by omega
  simp [translation, hij]

theorem mem_power_ker_iff (d k : ℕ) (v : Fin d → K) :
    v ∈ LinearMap.ker (shift K d ^ k).mulVecLin ↔
      ∀ j : Fin d, j.val + k < d → v j = 0 := by
  rw [shift_pow]
  change (translation K d k *ᵥ v = 0) ↔ _
  constructor
  · intro hv j hj
    let i : Fin d := ⟨j.val + k, hj⟩
    have hi := congrFun hv i
    rw [translation_mulVec_of_le K d k v i (by dsimp [i]; omega)] at hi
    simpa [i] using hi
  · intro hv
    funext i
    by_cases hi : k ≤ i.val
    · rw [translation_mulVec_of_le K d k v i hi]
      exact hv _ (by change (i.val - k) + k < d; omega)
    · exact translation_mulVec_of_lt K d k v i (by omega)

abbrev Tail (d k : ℕ) := {i : Fin d // d ≤ i.val + k}

def kernelEquivTail (d k : ℕ) :
    LinearMap.ker (shift K d ^ k).mulVecLin ≃ₗ[K] (Tail d k → K) where
  toFun v j := v.val j.val
  invFun f := ⟨fun j => if h : d ≤ j.val + k then f ⟨j, h⟩ else 0, by
    apply (mem_power_ker_iff K d k _).mpr
    intro j hj
    simp [show ¬d ≤ j.val + k by omega]⟩
  left_inv v := by
    apply Subtype.ext
    funext j
    dsimp
    split_ifs with h
    · rfl
    · exact ((mem_power_ker_iff K d k v.val).mp v.property j (by omega)).symm
  right_inv f := by
    funext j
    simp [j.property]
  map_add' v w := rfl
  map_smul' a v := rfl

def tailEquivFin (d k : ℕ) : Tail d k ≃ Fin (min d k) where
  toFun i := ⟨i.val.val - (d - min d k), by
    have hi := i.val.isLt
    have ht := i.property
    omega⟩
  invFun j := ⟨⟨d - min d k + j.val, by
    have hj := j.isLt
    omega⟩, by
    change d ≤ (d - min d k + j.val) + k
    have hj := j.isLt
    omega⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    have hi := i.val.isLt
    have ht := i.property
    dsimp
    omega
  right_inv j := by
    apply Fin.ext
    dsimp
    omega

theorem finrank_power_ker (d k : ℕ) :
    Module.finrank K (LinearMap.ker (shift K d ^ k).mulVecLin) = min d k := by
  rw [(kernelEquivTail K d k).finrank_eq]
  rw [Module.finrank_pi]
  exact Fintype.card_congr (tailEquivFin d k) |>.trans (Fintype.card_fin _)

end Feit.JordanStringPowerKernelR3
