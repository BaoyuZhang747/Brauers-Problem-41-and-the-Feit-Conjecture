import Feit.ProjectiveDiagonalCentralizerR6
import Feit.StandardMatrixFixedDeterminantR6

/-! An explicit diagonal source centralizer element adjusts a genuine matrix
inner correction to determinant one. Scalar stabilization is unchanged. This
is an algebraic-closure matrix statement; rationality is not inferred. -/
noncomputable section
namespace Feit.DiagonalSourceSpecialCorrectionR7
open Matrix GeneralLinearCentralizerDeterminantR6
variable (I J L : Type*) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field L]

theorem diagonal_commute (u : I→Lˣ) (i₀ : I) (c : Lˣ) :
    Commute (diagonalUnit I L i₀ c) (ProjectiveDiagonalCentralizerR6.diagonalUnit L I u) := by
  apply Units.ext
  change Matrix.diagonal _ * Matrix.diagonal _=Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

theorem scalar_law (f : MulAut (GeneralLinearGroup J L)) (s t k : GeneralLinearGroup J L)
    (z : Lˣ) (hk : Commute k s)
    (hs : (MulAut.conj t*f) s=GeneralLinearGroup.scalar J z*s) :
    (MulAut.conj (k*t)*f) s=GeneralLinearGroup.scalar J z*s := by
  change (k*t)*f s*(k*t)⁻¹=_
  change t*f s*t⁻¹=GeneralLinearGroup.scalar J z*s at hs
  calc
    (k*t)*f s*(k*t)⁻¹=k*(t*f s*t⁻¹)*k⁻¹ := by simp only [_root_.mul_inv_rev,mul_assoc]
    _=k*(GeneralLinearGroup.scalar J z*s)*k⁻¹ := by rw [hs]
    _=GeneralLinearGroup.scalar J z*(k*s*k⁻¹) := by
      rw [←mul_assoc,←GeneralLinearGroup.scalar_commute]
      simp only [mul_assoc]
    _=GeneralLinearGroup.scalar J z*s := by rw [hk.eq];simp only [mul_inv_cancel_right]

theorem special_correction (u : I→Lˣ) (i₀ : I)
    (e : GeneralLinearGroup I L≃*GeneralLinearGroup J L)
    (hdet : ∀ a,GeneralLinearGroup.det (e a)=GeneralLinearGroup.det a)
    (f : MulAut (GeneralLinearGroup J L)) (t : GeneralLinearGroup J L) (z : Lˣ)
    (hs : (MulAut.conj t*f) (e (ProjectiveDiagonalCentralizerR6.diagonalUnit L I u))=
      GeneralLinearGroup.scalar J z*e (ProjectiveDiagonalCentralizerR6.diagonalUnit L I u)) :
    ∃ y : SpecialLinearGroup J L,
      SpecialLinearGroup.toGL y=e (diagonalUnit I L i₀ (GeneralLinearGroup.det t)⁻¹)*t ∧
      (MulAut.conj (SpecialLinearGroup.toGL y)*f) (e (ProjectiveDiagonalCentralizerR6.diagonalUnit L I u))=
        GeneralLinearGroup.scalar J z*e (ProjectiveDiagonalCentralizerR6.diagonalUnit L I u) := by
  let k := e (diagonalUnit I L i₀ (GeneralLinearGroup.det t)⁻¹)
  have hk : Commute k (e (ProjectiveDiagonalCentralizerR6.diagonalUnit L I u)) :=
    (diagonal_commute I L u i₀ (GeneralLinearGroup.det t)⁻¹).map e.toMonoidHom
  have hd : GeneralLinearGroup.det (k*t)=1 := by
    rw [map_mul,show GeneralLinearGroup.det k=(GeneralLinearGroup.det t)⁻¹ from
      (hdet _).trans (StandardMatrixFixedDeterminantR6.diagonal_det L I _ _),inv_mul_cancel]
  let y : SpecialLinearGroup J L := ⟨(k*t).val,congrArg Units.val hd⟩
  have hy : SpecialLinearGroup.toGL y=k*t := Units.ext rfl
  exact ⟨y,hy,by rw [hy];exact scalar_law J L f _ t k z hk hs⟩
end Feit.DiagonalSourceSpecialCorrectionR7
