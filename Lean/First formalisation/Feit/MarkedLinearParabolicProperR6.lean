import Feit.MarkedLinearParabolicDeterminantR6
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! Properness and whole-center inclusion for the actual marked SL flag
parabolic.  The outside-to-outside transvection works over every field,
including the field with two elements, with no middle-dimension hypothesis. -/

noncomputable section
namespace Feit.MarkedLinearParabolicProperR6

open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicDeterminantR6

variable (K : Type*) [Field K] (l v : ℕ)

def lowerTransvection (hl : 0 < l) : Matrix.SpecialLinearGroup (Index l v) K :=
  Matrix.SpecialLinearGroup.transvection
    (show (Sum.inr (Sum.inr (⟨0, hl⟩ : Fin l)) : Index l v) ≠ Sum.inl ⟨0, hl⟩ by simp) 1

theorem lowerTransvection_not_mem (hl : 0 < l) :
    lowerTransvection K l v hl ∉ specialParabolic K l v := by
  intro h
  have he := h (i := Sum.inr (Sum.inr (⟨0, hl⟩ : Fin l)))
    (j := Sum.inl (⟨0, hl⟩ : Fin l)) (by simp :
      block l v (.inl ⟨0, hl⟩) < block l v (.inr (.inr ⟨0, hl⟩)))
  change (Matrix.transvection _ _ (1 : K)) _ _ = 0 at he
  simpa [Matrix.transvection, Matrix.single, Matrix.one_apply] using he

theorem specialParabolic_ne_top (hl : 0 < l) : specialParabolic K l v ≠ ⊤ := by
  intro h
  exact lowerTransvection_not_mem K l v hl (h.symm ▸ Subgroup.mem_top _)

theorem parabolic_ne_top (hl : 0 < l) : parabolic K l v ≠ ⊤ := by
  intro h
  apply lowerTransvection_not_mem K l v hl
  change Matrix.SpecialLinearGroup.toGL (lowerTransvection K l v hl) ∈ parabolic K l v
  rw [h]
  exact Subgroup.mem_top _

theorem center_le_specialLevi :
    Subgroup.center (Matrix.SpecialLinearGroup (Index l v) K) ≤ specialLevi K l v := by
  intro z hz
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
  change (Matrix.SpecialLinearGroup.toGL z).val.BlockTriangular (block l v) ∧
    (Matrix.SpecialLinearGroup.toGL z).val.BlockTriangular (OrderDual.toDual ∘ block l v)
  change (z : Matrix (Index l v) (Index l v) K).BlockTriangular (block l v) ∧
    (z : Matrix (Index l v) (Index l v) K).BlockTriangular (OrderDual.toDual ∘ block l v)
  rw [← he, Matrix.scalar_apply]
  exact ⟨Matrix.blockTriangular_diagonal _, Matrix.blockTriangular_diagonal _⟩

theorem center_le_specialParabolic :
    Subgroup.center (Matrix.SpecialLinearGroup (Index l v) K) ≤ specialParabolic K l v := by
  intro z hz
  exact levi_le_parabolic K l v (center_le_specialLevi K l v hz)

end Feit.MarkedLinearParabolicProperR6
