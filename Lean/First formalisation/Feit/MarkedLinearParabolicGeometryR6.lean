import Feit.GeneralLinearDeterminantQuotientR3
import Mathlib.LinearAlgebra.Matrix.Block

/-! The literal ordered (l,v,l) linear flag in marked_parabolic.tex 45--92.
The middle block may be empty.  The groups below are flag stabilizers and
block diagonal matrices on this actual ordered direct sum. -/

noncomputable section
namespace Feit.MarkedLinearParabolicGeometryR6

open Matrix

variable (K : Type*) [Field K]

section General
variable {I B : Type*} [Fintype I] [DecidableEq I] [LinearOrder B]
variable (b : I → B)

/-- The actual upper block triangular subgroup of matrix units. -/
def blockParabolic : Subgroup (Matrix I I K)ˣ where
  carrier := {g | g.val.BlockTriangular b}
  one_mem' := Matrix.blockTriangular_one
  mul_mem' := fun hg hh => hg.mul hh
  inv_mem' := by
    intro g hg
    letI := g.invertible
    change (↑(g⁻¹) : Matrix I I K).BlockTriangular b
    rw [Matrix.GeneralLinearGroup.coe_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg

@[simp] theorem mem_blockParabolic (g : (Matrix I I K)ˣ) :
    g ∈ blockParabolic K b ↔ g.val.BlockTriangular b := Iff.rfl

/-- The initial coordinate subspace through block t. -/
def coordinateSpace (t : B) : Submodule K (I → K) where
  carrier := {x | ∀ i, t < b i → x i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy i hi
    simp [hx i hi, hy i hi]
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

@[simp] theorem mem_coordinateSpace (t : B) (x : I → K) :
    x ∈ coordinateSpace K b t ↔ ∀ i, t < b i → x i = 0 := Iff.rfl

theorem single_mem_coordinateSpace (j : I) :
    Pi.single j (1 : K) ∈ coordinateSpace K b (b j) := by
  intro i hi
  have hij : i ≠ j := by rintro rfl; exact (lt_irrefl _ hi)
  simp [Pi.single_apply, hij]

theorem blockTriangular_preserves (A : Matrix I I K) (hA : A.BlockTriangular b)
    (t : B) (x : I → K) (hx : x ∈ coordinateSpace K b t) :
    A *ᵥ x ∈ coordinateSpace K b t := by
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hjt : b j ≤ t
  · exact mul_eq_zero.mpr (Or.inl (hA (lt_of_le_of_lt hjt hi)))
  · exact mul_eq_zero.mpr (Or.inr (hx j (lt_of_not_ge hjt)))

theorem blockTriangular_iff_preserves (A : Matrix I I K) :
    A.BlockTriangular b ↔ ∀ t x, x ∈ coordinateSpace K b t →
      A *ᵥ x ∈ coordinateSpace K b t := by
  refine ⟨blockTriangular_preserves K b A, ?_⟩
  intro h i j hij
  have hcol := h (b j) (Pi.single j 1) (single_mem_coordinateSpace K b j)
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hcol i hij

end General

/-- X₀ ⊕ V₀ ⊕ X₀′, retaining the two outside blocks when v=0. -/
abbrev Index (l v : ℕ) := Fin l ⊕ (Fin v ⊕ Fin l)

def block (l v : ℕ) : Index l v → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl _) => 1
  | Sum.inr (Sum.inr _) => 2

@[simp] theorem block_first (l v : ℕ) (i : Fin l) : block l v (.inl i) = 0 := rfl
@[simp] theorem block_middle (l v : ℕ) (i : Fin v) :
    block l v (.inr (.inl i)) = 1 := rfl
@[simp] theorem block_last (l v : ℕ) (i : Fin l) :
    block l v (.inr (.inr i)) = 2 := rfl

theorem block_le_two (l v : ℕ) (i : Index l v) : block l v i ≤ 2 := by
  rcases i with i | (i | i) <;> simp

abbrev ambient (l v : ℕ) := (Matrix (Index l v) (Index l v) K)ˣ
def parabolic (l v : ℕ) : Subgroup (ambient K l v) := blockParabolic K (block l v)
def levi (l v : ℕ) : Subgroup (ambient K l v) :=
  parabolic K l v ⊓ blockParabolic K (OrderDual.toDual ∘ block l v)
def firstSpace (l v : ℕ) : Submodule K (Index l v → K) :=
  coordinateSpace K (block l v) 0
def firstMiddleSpace (l v : ℕ) : Submodule K (Index l v → K) :=
  coordinateSpace K (block l v) 1

theorem levi_le_parabolic (l v : ℕ) : levi K l v ≤ parabolic K l v := inf_le_left

theorem mem_levi_iff (l v : ℕ) (g : ambient K l v) :
    g ∈ levi K l v ↔ ∀ i j, block l v i ≠ block l v j → g.val i j = 0 := by
  constructor
  · rintro ⟨hup, hdown⟩ i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact hdown hij
    · exact hup hij
  · intro h
    constructor
    · intro i j hij
      exact h i j (ne_of_gt hij)
    · intro i j hij
      exact h i j (ne_of_lt hij)

theorem mem_parabolic_iff_flag (l v : ℕ) (g : ambient K l v) :
    g ∈ parabolic K l v ↔
      (∀ x ∈ firstSpace K l v, g.val *ᵥ x ∈ firstSpace K l v) ∧
      (∀ x ∈ firstMiddleSpace K l v, g.val *ᵥ x ∈ firstMiddleSpace K l v) := by
  constructor
  · intro hg
    exact ⟨blockTriangular_preserves K (block l v) g.val hg 0,
      blockTriangular_preserves K (block l v) g.val hg 1⟩
  · rintro ⟨hfirst, hmiddle⟩ i j hij
    rcases j with j | (j | j)
    · have hx := hfirst _ (single_mem_coordinateSpace K (block l v) (.inl j))
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hx i hij
    · have hx := hmiddle _ (single_mem_coordinateSpace K (block l v) (.inr (.inl j)))
      simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hx i hij
    · have hi := block_le_two l v i
      simp only [block_last] at hij
      omega

theorem firstSpace_le_firstMiddleSpace (l v : ℕ) :
    firstSpace K l v ≤ firstMiddleSpace K l v := by
  intro x hx i hi
  exact hx i (lt_trans (by decide : 0 < 1) hi)

theorem empty_middle_flag (l : ℕ) : firstSpace K l 0 = firstMiddleSpace K l 0 := by
  apply le_antisymm (firstSpace_le_firstMiddleSpace K l 0)
  intro x hx i hi
  rcases i with i | (i | i)
  · simp at hi
  · exact Fin.elim0 i
  · exact hx _ (by simp)

end Feit.MarkedLinearParabolicGeometryR6
