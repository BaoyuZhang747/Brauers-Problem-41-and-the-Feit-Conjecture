import Feit.SourceLinearRationalCentralizerR6
import Feit.FullProjectiveCentralizerTransportR6

/-! The full projective centralizer of the SAME descended original source
lies in the actual rational GL subgroup. The scalar and source comparison
are derived from literal embedding, reindexing and the chosen conjugation;
no centralizer comparison or rational properness premise is supplied. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalProjectiveR6
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 ScalarLabelProjectiveCentralizerR6
open SourceLinearFrobeniusCentralizerR6 SourceLinearFixedReindexR6
open FiniteClassicalLangStatementR6 SourceLinearRationalCentralizerR6
open FullProjectiveCentralizerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n)
  (hn : 0 < n) (hLang : LinearStatement F L)

theorem reindex_scalar (c : Lˣ) :
    reindexGL F L d n lam (GeneralLinearGroup.scalar _ c) = GeneralLinearGroup.scalar (Fin n) c := by
  apply Units.ext
  ext i j
  change Matrix.diagonal (fun _ : Index L (scalarFrobenius F L) d n lam => (c : L))
    ((indexEquiv F L d n lam).symm i) ((indexEquiv F L d n lam).symm j) =
      Matrix.diagonal (fun _ : Fin n => (c : L)) i j
  simp only [Matrix.diagonal_apply, (indexEquiv F L d n lam).symm.injective.eq_iff]

theorem embedding_scalar (c : Fˣ) :
    FiniteFieldFixedMatricesR3.unitEmbedding (I := Fin n) (algebraMap F L)
      (GeneralLinearGroup.scalar (Fin n) c) =
        GeneralLinearGroup.scalar (Fin n) (Units.map (algebraMap F L).toMonoidHom c) :=
  GeneralLinearGroup.map_scalar (algebraMap F L) c

theorem pullback_scalar (c : Fˣ) :
    pullback F L d n lam hn hLang (GeneralLinearGroup.scalar (Fin n) c) =
      GeneralLinearGroup.scalar _ (Units.map (algebraMap F L).toMonoidHom c) := by
  apply (reindexGL F L d n lam).injective
  rw [pullback_formula, MulEquiv.apply_symm_apply, reindex_scalar, embedding_scalar]
  rw [← GeneralLinearGroup.scalar_commute]
  simp only [mul_assoc, inv_mul_cancel, mul_one]

theorem pullback_source :
    pullback F L d n lam hn hLang (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang) =
      matrix L (scalarFrobenius F L) d n lam := by
  change ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).symm
    ((SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang)
      (fixedSourcePoint F L d n lam))).val = _
  rw [MulEquiv.symm_apply_apply]
  rfl

theorem fullProjective_le :
    fullCentralizer F (Fin n) (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang) ≤
      rationalGL F L d n lam hn hLang := by
  intro g hg
  apply (rationalGL_mem F L d n lam hn hLang g).mpr
  apply original_fullProjective_le F L d n lam
  have hp := FullProjectiveCentralizerTransportR6.map_mem
    (pullback F L d n lam hn hLang) (Units.map (algebraMap F L).toMonoidHom)
    (pullback_scalar F L d n lam hn hLang)
    (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang) g hg
  rw [pullback_source] at hp
  exact hp

theorem sourcePoint_mem : SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang ∈
    rationalGL F L d n lam hn hLang := by
  apply fullProjective_le F L d n lam hn hLang
  apply (mem_fullCentralizer_iff F (Fin n) _ _).mpr
  exact ⟨1, by simp only [map_one, one_mul]⟩

theorem special_fullProjective_le :
    (fullCentralizer F (Fin n) (SourceLinearLangChoiceR6.sourcePoint F L d n lam hn hLang)).comap
      SpecialLinearGroup.toGL ≤ rationalSL F L d n lam hn hLang := by
  rw [rationalSL_eq_comap]
  exact Subgroup.comap_mono (fullProjective_le F L d n lam hn hLang)

end Feit.SourceLinearRationalProjectiveR6
