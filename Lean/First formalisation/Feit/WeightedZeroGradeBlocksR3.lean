import Feit.MatrixWeightTracePairingR2
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The actual degree-zero matrix algebra is the product of the full matrix
algebras on its equal-weight spaces. The index set is the literal range of the
integer weights, including the empty total index case. This is a coordinate
dependency for the graded Levi action; no algebraic-group or density statement
is asserted. -/

noncomputable section
namespace Feit.WeightedZeroGradeBlocksR3
open MatrixWeightTracePairingR2

variable {n : Type*} [Fintype n] [DecidableEq n] (w : n → ℤ)

abbrev Weight := Set.range w
abbrev Fiber (a : Weight w) := {i : n // w i = a.val}

instance weightFintype : Fintype (Weight w) := (Set.finite_range w).fintype

/-- The canonical disjoint union of the actual weight fibers is the original
matrix index, without any basis or ordering choices. -/
def indexEquiv : (Σ a : Weight w, Fiber w a) ≃ n where
  toFun x := x.2.val
  invFun i := ⟨⟨w i, ⟨i, rfl⟩⟩, ⟨i, rfl⟩⟩
  left_inv := by
    rintro ⟨⟨a, ha⟩, ⟨i, hi⟩⟩
    dsimp at hi
    subst a
    rfl
  right_inv _ := rfl

variable (K : Type*) [Field K]

abbrev BlockProduct := ∀ a : Weight w, Matrix (Fiber w a) (Fiber w a) K

/-- Degree zero with its inherited, literal matrix algebra operations. -/
def zeroGrade : Subalgebra K (Matrix n n K) where
  carrier := grade K w 0
  zero_mem' := (grade K w 0).zero_mem
  add_mem' := (grade K w 0).add_mem
  one_mem' := by
    intro i j hij
    exact Matrix.one_apply_ne (fun h => hij (by simp [h]))
  mul_mem' := by
    intro x y hx hy
    simpa using mul_mem_grade w 0 0 x y hx hy
  algebraMap_mem' c := by
    intro i j hij
    have h : i ≠ j := fun h => hij (by simp [h])
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply_ne h]

@[simp] theorem mem_zeroGrade (x : Matrix n n K) :
    x ∈ zeroGrade w K ↔ x ∈ grade K w 0 := Iff.rfl

/-- The ordinary block-diagonal algebra map on the disjoint union of fibers. -/
def blockDiagonalAlgHom : BlockProduct w K →ₐ[K]
    Matrix (Σ a : Weight w, Fiber w a) (Σ a : Weight w, Fiber w a) K :=
  { Matrix.blockDiagonal'RingHom (Fiber w) K with
    commutes' c := by
      change Matrix.blockDiagonal' (algebraMap K (BlockProduct w K) c) = _
      rw [Algebra.algebraMap_eq_smul_one, Matrix.blockDiagonal'_smul,
        Matrix.blockDiagonal'_one, Algebra.algebraMap_eq_smul_one] }

/-- Literal insertion of the equal-weight blocks into the original matrix. -/
def blockEmbedding : BlockProduct w K →ₐ[K] Matrix n n K :=
  (Matrix.reindexAlgEquiv K K (indexEquiv w)).toAlgHom.comp (blockDiagonalAlgHom w K)

theorem blockEmbedding_reindex (B : BlockProduct w K)
    (i j : Σ a : Weight w, Fiber w a) :
    blockEmbedding w K B (indexEquiv w i) (indexEquiv w j) =
      Matrix.blockDiagonal' B i j := by
  simp [blockEmbedding, blockDiagonalAlgHom, Matrix.reindex_apply]

@[simp] theorem blockEmbedding_fiber (B : BlockProduct w K)
    (a : Weight w) (i j : Fiber w a) :
    blockEmbedding w K B i.val j.val = B a i j := by
  change blockEmbedding w K B (indexEquiv w ⟨a, i⟩) (indexEquiv w ⟨a, j⟩) = _
  rw [blockEmbedding_reindex, Matrix.blockDiagonal'_apply_eq]

theorem blockEmbedding_mem (B : BlockProduct w K) :
    blockEmbedding w K B ∈ zeroGrade w K := by
  intro i j hij
  obtain ⟨⟨a, i⟩, rfl⟩ := (indexEquiv w).surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := (indexEquiv w).surjective j
  rw [blockEmbedding_reindex]
  apply Matrix.blockDiagonal'_apply_ne
  intro hab
  subst b
  exact hij (by change w i.val - w j.val = 0; rw [i.property, j.property, sub_self])

/-- Extraction reads exactly the entries on each equal-weight fiber. -/
def extract (x : Matrix n n K) : BlockProduct w K :=
  fun _ i j => x i.val j.val

@[simp] theorem extract_blockEmbedding (B : BlockProduct w K) :
    extract w K (blockEmbedding w K B) = B := by
  funext a i j
  exact blockEmbedding_fiber w K B a i j

theorem blockEmbedding_extract (x : Matrix n n K) (hx : x ∈ zeroGrade w K) :
    blockEmbedding w K (extract w K x) = x := by
  ext i j
  obtain ⟨⟨a, i⟩, rfl⟩ := (indexEquiv w).surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := (indexEquiv w).surjective j
  rw [blockEmbedding_reindex]
  by_cases hab : a = b
  · subst b
    rw [Matrix.blockDiagonal'_apply_eq]
    rfl
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hab]
    symm
    apply hx
    intro he
    apply hab
    apply Subtype.ext
    change w i.val - w j.val = 0 at he
    rw [i.property, j.property] at he
    exact sub_eq_zero.mp he

theorem blockEmbedding_injective : Function.Injective (blockEmbedding w K) :=
  Function.LeftInverse.injective (extract_blockEmbedding w K)

/-- The actual product of matrix algebras, identified with degree zero. -/
def blockEquiv : BlockProduct w K ≃ₐ[K] zeroGrade w K :=
  AlgEquiv.ofBijective
    ((blockEmbedding w K).codRestrict (zeroGrade w K) (blockEmbedding_mem w K))
    ⟨fun _ _ h => blockEmbedding_injective w K (congrArg Subtype.val h),
      fun x => ⟨extract w K x.val, Subtype.ext (blockEmbedding_extract w K x.val x.property)⟩⟩

@[simp] theorem blockEquiv_val (B : BlockProduct w K) :
    (blockEquiv w K B).val = blockEmbedding w K B := rfl

@[simp] theorem blockEquiv_symm_apply (x : zeroGrade w K) :
    (blockEquiv w K).symm x = extract w K x.val := by
  apply (blockEquiv w K).injective
  apply Subtype.ext
  simp only [AlgEquiv.apply_symm_apply, blockEquiv_val]
  exact (blockEmbedding_extract w K x.val x.property).symm

theorem mem_range_blockEmbedding (x : Matrix n n K) :
    x ∈ (blockEmbedding w K).range ↔ x ∈ grade K w 0 := by
  constructor
  · rintro ⟨B, rfl⟩
    exact blockEmbedding_mem w K B
  · intro hx
    exact ⟨extract w K x, blockEmbedding_extract w K x hx⟩

end Feit.WeightedZeroGradeBlocksR3
