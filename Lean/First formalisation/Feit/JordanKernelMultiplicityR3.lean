import Feit.CenteredJordanPowerKernelR3

/-! Positive Jordan-string multiplicities are determined by the actual
power-kernel dimensions. Zero-length summands are deliberately not counted
as Jordan blocks, since they contribute no vector-space coordinates. -/

noncomputable section
namespace Feit.JordanKernelMultiplicityR3
open CenteredJordanSumR2 CenteredJordanPowerKernelR3
open scoped BigOperators

variable {S : Type*} [Fintype S] [DecidableEq S]

def tailCount (lengths : S → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun s => k < lengths s)).card

def multiplicity (lengths : S → ℕ) (d : ℕ) : ℕ :=
  (Finset.univ.filter (fun s => lengths s = d)).card

omit [DecidableEq S] in
theorem tailCount_succ (lengths : S → ℕ) (k : ℕ) :
    tailCount lengths k = multiplicity lengths (k + 1) + tailCount lengths (k + 1) := by
  have h (s : S) : (if k < lengths s then 1 else 0 : ℕ) =
      (if lengths s = k + 1 then 1 else 0) + (if k + 1 < lengths s then 1 else 0) := by
    split_ifs <;> omega
  calc
    tailCount lengths k = ∑ s, (if k < lengths s then 1 else 0 : ℕ) := by
      simp [tailCount]
    _ = ∑ s, ((if lengths s = k + 1 then 1 else 0) +
      (if k + 1 < lengths s then 1 else 0)) := Finset.sum_congr rfl (fun s _ => h s)
    _ = multiplicity lengths (k + 1) + tailCount lengths (k + 1) := by
      rw [Finset.sum_add_distrib]
      simp [multiplicity, tailCount]

variable (K : Type*) [Field K]
variable {T : Type*} [Fintype T] [DecidableEq T]

theorem tailCount_eq_of_kernel_dimensions (lengths : S → ℕ) (lengths' : T → ℕ)
    (h : ∀ k, Module.finrank K (LinearMap.ker (shiftOperator lengths K ^ k).mulVecLin) =
      Module.finrank K (LinearMap.ker (shiftOperator lengths' K ^ k).mulVecLin)) (k : ℕ) :
    tailCount lengths k = tailCount lengths' k := by
  have h1 := power_kernel_increment K lengths k
  have h2 := power_kernel_increment K lengths' k
  rw [h (k+1), h k] at h1
  change _ = _ + tailCount lengths k at h1
  change _ = _ + tailCount lengths' k at h2
  omega

theorem multiplicity_eq_of_kernel_dimensions (lengths : S → ℕ) (lengths' : T → ℕ)
    (h : ∀ k, Module.finrank K (LinearMap.ker (shiftOperator lengths K ^ k).mulVecLin) =
      Module.finrank K (LinearMap.ker (shiftOperator lengths' K ^ k).mulVecLin))
    (d : ℕ) (hd : 0 < d) : multiplicity lengths d = multiplicity lengths' d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h1 := tailCount_succ lengths k
  have h2 := tailCount_succ lengths' k
  rw [tailCount_eq_of_kernel_dimensions K lengths lengths' h k,
    tailCount_eq_of_kernel_dimensions K lengths lengths' h (k+1)] at h1
  simpa only [Nat.succ_eq_add_one] using Nat.add_right_cancel (h1.symm.trans h2)

end Feit.JordanKernelMultiplicityR3
