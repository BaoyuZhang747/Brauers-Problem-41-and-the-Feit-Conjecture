import Feit.CenteredDegreeZeroCentralizerR2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The literal degree-zero centralizer of distinct centered Jordan strings.
This supplies the converse, uniqueness and determinant calculation for the
matrix centralizer in uniform_staircases.tex. Algebraic connectedness and
rational orbit/transporter statements are separate obligations. -/

noncomputable section
namespace Feit.CenteredBlockScalarCentralizerR3
open CenteredJordanSumR2 MatrixWeightTracePairingR2

variable {S K : Type*} [Fintype S] [DecidableEq S] [Field K]
variable (lengths : S → ℕ)

def blockScalar (c : S → K) : Matrix (Index lengths) (Index lengths) K :=
  Matrix.blockDiagonal' fun s => Matrix.scalar (Fin (lengths s)) (c s)

omit [Fintype S] in
theorem blockScalar_eq_diagonal (c : S → K) :
    blockScalar lengths c = Matrix.diagonal (fun i : Index lengths => c i.1) := by
  exact Matrix.blockDiagonal'_diagonal _

@[simp] theorem blockScalar_entry (c : S → K) (s : S) (i : Fin (lengths s)) :
    blockScalar lengths c ⟨s,i⟩ ⟨s,i⟩ = c s := by
  simp [blockScalar_eq_diagonal]

theorem blockScalar_mem_grade (c : S → K) :
    blockScalar lengths c ∈ grade K (weights lengths) 0 := by
  intro i j hij
  rw [blockScalar_eq_diagonal]
  apply Matrix.diagonal_apply_ne
  intro h
  subst j
  exact hij (sub_self _)

theorem blockScalar_commutes (c : S → K) :
    shiftOperator lengths K * blockScalar lengths c =
      blockScalar lengths c * shiftOperator lengths K := by
  unfold shiftOperator blockScalar
  rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
  congr 1
  funext s
  ext i j
  simp [Matrix.scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]

theorem mem_grade_and_commutes_iff (hl : Function.Injective lengths)
    (x : Matrix (Index lengths) (Index lengths) K) :
    (x ∈ grade K (weights lengths) 0 ∧
      shiftOperator lengths K * x = x * shiftOperator lengths K) ↔
      ∃ c : S → K, x = blockScalar lengths c := by
  constructor
  · rintro ⟨hg,hc⟩
    exact CenteredDegreeZeroCentralizerR2.exists_block_scalars lengths hl x hc hg
  · rintro ⟨c,rfl⟩
    exact ⟨blockScalar_mem_grade lengths c,blockScalar_commutes lengths c⟩

theorem blockScalar_injective (hp : ∀ s, 0 < lengths s) :
    Function.Injective (blockScalar lengths : (S → K) → _) := by
  intro c d h
  funext s
  have he := congrArg (fun x : Matrix (Index lengths) (Index lengths) K =>
    x ⟨s,⟨0,hp s⟩⟩ ⟨s,⟨0,hp s⟩⟩) h
  simpa using he

@[simp] theorem blockScalar_one : blockScalar lengths (1 : S → K) = 1 := by
  simp [blockScalar_eq_diagonal]

@[simp] theorem blockScalar_mul (c d : S → K) :
    blockScalar lengths (c * d) = blockScalar lengths c * blockScalar lengths d := by
  simp [blockScalar_eq_diagonal, Matrix.diagonal_mul_diagonal]

theorem det_blockScalar (c : S → K) :
    (blockScalar lengths c).det = ∏ s, c s ^ lengths s := by
  rw [blockScalar_eq_diagonal, Matrix.det_diagonal]
  simp [Fintype.prod_sigma]

theorem exists_unique_block_scalars (hl : Function.Injective lengths)
    (hp : ∀ s, 0 < lengths s) (x : Matrix (Index lengths) (Index lengths) K)
    (hg : x ∈ grade K (weights lengths) 0)
    (hc : shiftOperator lengths K * x = x * shiftOperator lengths K) :
    ∃! c : S → K, x = blockScalar lengths c := by
  obtain ⟨c,hc'⟩ := (mem_grade_and_commutes_iff lengths hl x).mp ⟨hg,hc⟩
  refine ⟨c,hc',?_⟩
  intro d hd
  exact blockScalar_injective lengths hp (hd.symm.trans hc')

end Feit.CenteredBlockScalarCentralizerR3
