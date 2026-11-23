import Feit.CenteredJordanSumR2

/-! Degree-zero centralizers of the literal centered Jordan strings.
Distinct lengths force every off-diagonal block to vanish. A diagonal block
is scalar by the actual shift intertwining equations, in all characteristics. -/

noncomputable section
namespace Feit.CenteredDegreeZeroCentralizerR2
open JordanStringMatricesR2 CenteredJordanStringsR2 CenteredJordanSumR2
open MatrixWeightTracePairingR2

variable {K : Type*} [Field K]

theorem unequal_lengths_eq_zero {d e : ℕ} (hne : d ≠ e)
    (x : Matrix (Fin d) (Fin e) K)
    (hc : shift K d * x = x * shift K e)
    (hg : x ∈ rectangularGrade K d e 0) : x = 0 := by
  by_contra hx
  have h := degree_le_neg_abs 0 x hc hg hx
  have ha := abs_nonneg ((d : ℤ) - e)
  have hz : |(d : ℤ) - e| = 0 := by omega
  have he := abs_eq_zero.mp hz
  omega

theorem diagonal_entry_eq {d : ℕ} (hd : 0 < d)
    (x : Matrix (Fin d) (Fin d) K)
    (hc : shift K d * x = x * shift K d) (i : Fin d) :
    x i i = x ⟨0, hd⟩ ⟨0, hd⟩ := by
  let z : Fin d := ⟨0, hd⟩
  have h := congrArg (fun A : Matrix (Fin d) (Fin d) K => A i z)
    (translation_intertwines x hc i.val)
  rw [translation_mul_apply_of_le i.val x i z le_rfl,
    mul_translation_apply_of_lt i.val x i z (by dsimp [z]; omega)] at h
  simpa [z] using h.symm

theorem single_string_scalar {d : ℕ} (x : Matrix (Fin d) (Fin d) K)
    (hc : shift K d * x = x * shift K d)
    (hg : x ∈ rectangularGrade K d d 0) :
    ∃ c : K, x = Matrix.scalar (Fin d) c := by
  by_cases hd : 0 < d
  · refine ⟨x ⟨0, hd⟩ ⟨0, hd⟩, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      simpa using diagonal_entry_eq hd x hc i
    · have hweight : weight d i - weight d j ≠ 0 := by
        intro h
        apply hij
        apply Fin.ext
        dsimp [weight] at h
        omega
      simpa [Matrix.scalar, Matrix.diagonal, hij] using hg i j hweight
  · refine ⟨0, ?_⟩
    ext i j
    exfalso
    have hi := i.isLt
    omega

variable {S : Type*} [Fintype S] [DecidableEq S] (lengths : S → ℕ)

theorem distinct_block_eq_zero (hl : Function.Injective lengths)
    (x : Matrix (Index lengths) (Index lengths) K)
    (hc : shiftOperator lengths K * x = x * shiftOperator lengths K)
    (hg : x ∈ grade K (weights lengths) 0) (s t : S) (hst : s ≠ t) :
    block x s t = 0 := by
  have hblock := congrArg (fun A => block A s t) hc
  rw [block_shift_mul, block_mul_shift] at hblock
  exact unequal_lengths_eq_zero (fun h => hst (hl h)) (block x s t) hblock
    (block_mem_grade 0 x hg s t)

/-- An actual degree-zero commuting matrix on distinct strings is a block
scalar matrix. No centralizer description is supplied as a hypothesis. -/
theorem exists_block_scalars (hl : Function.Injective lengths)
    (x : Matrix (Index lengths) (Index lengths) K)
    (hc : shiftOperator lengths K * x = x * shiftOperator lengths K)
    (hg : x ∈ grade K (weights lengths) 0) :
    ∃ c : S → K, x = Matrix.blockDiagonal' (fun s => Matrix.scalar (Fin (lengths s)) (c s)) := by
  have hex (s : S) : ∃ c : K, block x s s = Matrix.scalar (Fin (lengths s)) c := by
    have hblock := congrArg (fun A => block A s s) hc
    rw [block_shift_mul, block_mul_shift] at hblock
    exact single_string_scalar (block x s s) hblock (block_mem_grade 0 x hg s s)
  choose c hc' using hex
  refine ⟨c, ?_⟩
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases hst : s = t
  · subst t
    rw [Matrix.blockDiagonal'_apply_eq]
    exact congrArg (fun A => A i j) (hc' s)
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hst]
    exact congrArg (fun A => A i j) (distinct_block_eq_zero lengths hl x hc hg s t hst)

end Feit.CenteredDegreeZeroCentralizerR2
