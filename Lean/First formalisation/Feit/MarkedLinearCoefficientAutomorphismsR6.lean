import Feit.MarkedLinearParabolicProjectionR6
import Feit.MatrixGraphFrobeniusR3

/-! Actual coefficient automorphisms preserve the marked flag, diagonal
Levi, radical and determinant-one condition, with the same projection. -/

noncomputable section
namespace Feit.MarkedLinearCoefficientAutomorphismsR6
open Matrix MarkedLinearParabolicGeometryR6 MarkedLinearParabolicProjectionR6
open MatrixGraphFrobeniusR3

variable (K : Type*) [Field K] (l v : ℕ) (τ : K ≃+* K)

theorem parabolic_mem_iff (g : ambient K l v) :
    coefficients τ g ∈ parabolic K l v ↔ g ∈ parabolic K l v := by
  constructor
  · intro hg i j hij
    have h := hg hij
    exact τ.injective (h.trans τ.map_zero.symm)
  · intro hg i j hij
    change τ (g.val i j) = 0
    rw [hg hij, map_zero]

theorem levi_mem_iff (g : ambient K l v) :
    coefficients τ g ∈ levi K l v ↔ g ∈ levi K l v := by
  rw [mem_levi_iff, mem_levi_iff]
  constructor
  · intro hg i j hij
    exact τ.injective ((hg i j hij).trans τ.map_zero.symm)
  · intro hg i j hij
    change τ (g.val i j) = 0
    rw [hg i j hij, map_zero]

theorem diagonalPart_map (A : Matrix (Index l v) (Index l v) K) :
    diagonalPart K l v (A.map τ) = (diagonalPart K l v A).map τ := by
  ext i j
  by_cases hij : block l v i = block l v j <;> simp [diagonalPart, hij]

theorem radical_mem_iff (g : ambient K l v) :
    coefficients τ g ∈ unipotentRadical K l v ↔ g ∈ unipotentRadical K l v := by
  rw [mem_unipotentRadical_iff, mem_unipotentRadical_iff, parabolic_mem_iff]
  change (_ ∧ diagonalPart K l v (g.val.map τ) = 1) ↔ _
  rw [diagonalPart_map]
  have he : (diagonalPart K l v g.val).map τ = 1 ↔ diagonalPart K l v g.val = 1 := by
    have hone : (1 : Matrix (Index l v) (Index l v) K).map τ = 1 := by
      ext i j
      simp [Matrix.one_apply]
    constructor
    · intro h
      have h' := h.trans hone.symm
      ext i j
      exact τ.injective (congr_fun₂ h' i j)
    · intro h
      rw [h, hone]
  rw [he]

theorem determinant_one_iff (g : ambient K l v) :
    (coefficients τ g).val.det = 1 ↔ g.val.det = 1 := by
  have hd : (coefficients τ g).val.det = τ g.val.det :=
    (RingHom.map_det τ.toRingHom g.val).symm
  rw [hd, ← τ.map_one, τ.injective.eq_iff, τ.map_one]

theorem specialParabolic_mem_iff (g : ambient K l v) :
    (coefficients τ g ∈ parabolic K l v ∧ (coefficients τ g).val.det = 1) ↔
      (g ∈ parabolic K l v ∧ g.val.det = 1) := by
  rw [parabolic_mem_iff, determinant_one_iff]

theorem specialLevi_mem_iff (g : ambient K l v) :
    (coefficients τ g ∈ levi K l v ∧ (coefficients τ g).val.det = 1) ↔
      (g ∈ levi K l v ∧ g.val.det = 1) := by
  rw [levi_mem_iff, determinant_one_iff]

theorem projection_coefficients (g : parabolic K l v) :
    (leviProjection K l v ⟨coefficients τ g.val,
      (parabolic_mem_iff K l v τ g.val).mpr g.property⟩).val =
      coefficients τ (leviProjection K l v g).val := by
  apply Units.ext
  exact diagonalPart_map K l v τ g.val.val

end Feit.MarkedLinearCoefficientAutomorphismsR6
