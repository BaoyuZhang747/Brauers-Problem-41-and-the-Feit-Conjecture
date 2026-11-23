import Feit.TypeABlockMatrixRootsR8
import Feit.TypeAProjectiveDiagonalEmbeddingR8

/-! WORK ONLY. The projective transvection with label (i,j) transforms by
the literal dual root character, namely the original SL coroot e_i-e_j.
Arbitrary diagonal GL representatives are used before the actual PGL quotient;
no determinant-one choice or scalar root is required. This identifies a root
direction, not generation or reduced subgroup recognition. -/
noncomputable section
open Matrix
set_option backward.isDefEq.respectTransparency false
namespace Feit.TypeAProjectiveRootCharacterR10
open TypeABlockMatrixRootsR8 TypeADiagonalLatticesR8
open TypeADiagonalTorusRepresentationR8 TypeAProjectiveDiagonalEmbeddingR8
open ProjectiveDiagonalCentralizerR6
variable (I L : Type) [Fintype I] [DecidableEq I] [Field L]

theorem diagonal_root_commute (t : I → Lˣ) (i j : I) (hij : i≠j) (x : L) :
    diagonalUnit L I t*SpecialLinearGroup.toGL
      (rootHom I L i j hij (Multiplicative.ofAdd x))=
    SpecialLinearGroup.toGL
      (rootHom I L i j hij (Multiplicative.ofAdd (((t i/t j:Lˣ):L)*x)))*
        diagonalUnit L I t := by
  apply Units.ext
  change Matrix.diagonal (fun k=>(t k:L))*(1+Matrix.single i j x)=
    (1+Matrix.single i j (((t i/t j:Lˣ):L)*x))*Matrix.diagonal (fun k=>(t k:L))
  rw [Matrix.mul_add,Matrix.add_mul,mul_one,one_mul]
  congr 1
  ext k l
  simp only [Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases hk : k=i
  · subst k
    by_cases hl : l=j
    · subst l
      simp only [Matrix.single_apply_same]
      have hu : ((t i/t j:Lˣ):L)*(t j:L)=(t i:L) :=
        congrArg Units.val (div_mul_cancel (t i) (t j))
      calc
        _=(((t i/t j:Lˣ):L)*(t j:L))*x := by rw [hu]
        _=_ := by ring
    · simp [Matrix.single_apply,hl,Ne.symm hl]
  · simp [Matrix.single_apply,hk,Ne.symm hk]

theorem diagonal_conjugates_root (t : I → Lˣ) (i j : I) (hij : i≠j) (x : L) :
    diagonalUnit L I t*SpecialLinearGroup.toGL
      (rootHom I L i j hij (Multiplicative.ofAdd x))*(diagonalUnit L I t)⁻¹=
    SpecialLinearGroup.toGL
      (rootHom I L i j hij (Multiplicative.ofAdd (((t i/t j:Lˣ):L)*x))) := by
  rw [diagonal_root_commute,mul_inv_cancel_right]

theorem projective_diagonal_conjugates_root (t : I → Lˣ)
    (i j : I) (hij : i≠j) (x : L) :
    ProjGenLinGroup.mk (diagonalUnit L I t)*
      ProjGenLinGroup.mk (SpecialLinearGroup.toGL
        (rootHom I L i j hij (Multiplicative.ofAdd x)))*
      (ProjGenLinGroup.mk (diagonalUnit L I t))⁻¹=
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL
      (rootHom I L i j hij (Multiplicative.ofAdd (((t i/t j:Lˣ):L)*x)))) := by
  simpa only [map_mul,map_inv] using congrArg ProjGenLinGroup.mk
    (diagonal_conjugates_root I L t i j hij x)

/-- The actual projective diagonal evaluation uses the SAME coroot label. -/
theorem projective_root_character (t : ProjectiveDiagonal I Lˣ)
    (i j : I) (hij : i≠j) (x : L) :
    embedding I L t*ProjGenLinGroup.mk (SpecialLinearGroup.toGL
      (rootHom I L i j hij (Multiplicative.ofAdd x)))*(embedding I L t)⁻¹=
    ProjGenLinGroup.mk (SpecialLinearGroup.toGL
      (rootHom I L i j hij (Multiplicative.ofAdd
        (((Additive.toMul ((projectiveEvaluation I Lˣ t).toAdd (coroot I i j)):Lˣ):L)*x)))) := by
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective (commonScalar I Lˣ).range t
  rw [embedding_mk]
  change _=ProjGenLinGroup.mk (SpecialLinearGroup.toGL
    (rootHom I L i j hij (Multiplicative.ofAdd
      (((Additive.toMul (projectiveEvaluationRaw I Lˣ u (coroot I i j)):Lˣ):L)*x))))
  rw [projectiveEvaluation_coroot]
  exact projective_diagonal_conjugates_root I L u i j hij x

end Feit.TypeAProjectiveRootCharacterR10
