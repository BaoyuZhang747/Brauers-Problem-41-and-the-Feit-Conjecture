import Feit.SourceLinearSpecialRegularWordR8
import Feit.SourceUnitarySpecialRegularWordR8
import Feit.SourceFixedDiagonalBaseChangeR8

/-! Actual SAME-h matrix identities for the chosen special-left source words.
The input matrix is arbitrary over L: no finite-point inference is used.
The additional factor is the retained fixed diagonal in original coordinates. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceSpecialWordMatrixR8
open Matrix FiniteTorusCharacterFourierR3 SourceScalarDualOrbitsR5
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open FiniteFieldFixedMatricesR3 StandardUnitaryMatrixActionsR7
open MatrixPermutationConjugationR3 SourceOptionalWordMatrixR8

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]

namespace Linear
variable (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
variable (b : Bool) (k : ℕ) (c : fixedTorus (scalarFrobenius F L) 1)
  (hc : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (scalarFrobenius F L) d n lam x)
local notation "H" => SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang
local notation "T" => SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang
local notation "g" => SourceLinearWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang
local notation "v" => SourceLinearOrbitPairedActionR7.permutation F L p d n lam b k c hc

def diagonalMatrix : GeneralLinearGroup (Fin n) L :=
  SourceLinearFixedReindexR6.reindexGL F L d n lam
    (((T).symm (SourceLinearFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang g⁻¹)).val)

theorem correction_embedding :
    unitEmbedding (algebraMap F L) ((SourceLinearFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang g⁻¹))=
      H*diagonalMatrix F L p d n lam hn hLang b k c hc*H⁻¹ := by
  have hh := SourceLinearLangChoiceR6.fixedToStandard_embedding F L d n lam hn hLang ((T).symm (SourceLinearFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang g⁻¹))
  rw [MulEquiv.apply_symm_apply] at hh
  exact hh

theorem specialLeft_embedding :
    unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g))=
      H*diagonalMatrix F L p d n lam hn hLang b k c hc*permutationUnit L v*
        (matrixAction L (iterateFrobeniusEquiv L p k) b H)⁻¹ := by
  rw [SourceLinearFixedDiagonalAdjustmentR8.specialLeft_toGL,map_mul,
    SourceLinearWholeWordRecognitionR8.inner_embedding,correction_embedding F L p d n lam hn hLang b k c hc]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem all_matrix_square (x : GeneralLinearGroup (Fin n) L) :
    unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g))*
      matrixAction L (iterateFrobeniusEquiv L p k) b (H*x*H⁻¹)*
        (unitEmbedding (algebraMap F L) (SpecialLinearGroup.toGL (SourceLinearFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang g)))⁻¹=
      H*(diagonalMatrix F L p d n lam hn hLang b k c hc*
        WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L v b (iterateFrobeniusEquiv L p k) x*
          (diagonalMatrix F L p d n lam hn hLang b k c hc)⁻¹)*H⁻¹ := by
  rw [specialLeft_embedding F L p d n lam hn hLang b k c hc,ambient_eq]
  simpa only [mul_assoc,_root_.mul_inv_rev] using
    conjugator_action H (diagonalMatrix F L p d n lam hn hLang b k c hc*permutationUnit L v)
      (matrixAction L (iterateFrobeniusEquiv L p k) b) x

end Linear

namespace Unitary
variable (d n : ℕ) [Finite (fixedTorus (inverseFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (inverseFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
variable (K : Type) [Field K] [Algebra F K] (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
variable (b : Bool) (k : ℕ) (c : fixedTorus (inverseFrobenius F L) 1)
  (hc : ∀x,weight L (inverseFrobenius F L) d n lam
    (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=weight L (inverseFrobenius F L) d n lam x)
local notation "H" => SourceUnitaryLangDescentR6.solution F L d n lam hn hLang
local notation "T" => SourceUnitaryLangDescentR6.equiv F L d n lam hn hLang K hquad e
local notation "g" => SourceUnitaryWholeWordRecognitionR8.inner F L p d n lam hn b k c hc hLang K hquad e
local notation "v" => SourceUnitaryOrbitPairedActionR7.permutation F L p d n lam b k c hc

def diagonalMatrix : GeneralLinearGroup (Fin n) L :=
  SourceUnitaryFixedReindexR6.reindexGL F L d n lam
    (((T).symm (SourceUnitaryFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang K hquad e g⁻¹)).val)

theorem correction_embedding :
    unitEmbedding e.toRingHom ((SourceUnitaryFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang K hquad e g⁻¹).val)=
      H*diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc*H⁻¹ := by
  have hh := SourceUnitaryLangDescentR6.equiv_embedding F L d n lam hn hLang K hquad e ((T).symm (SourceUnitaryFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang K hquad e g⁻¹))
  rw [MulEquiv.apply_symm_apply] at hh
  exact hh

theorem specialLeft_embedding :
    unitEmbedding e.toRingHom ((SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g).val)=
      H*diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc*permutationUnit L v*
        (matrixAction L (iterateFrobeniusEquiv L p k) b H)⁻¹ := by
  change unitEmbedding e.toRingHom ((SourceUnitaryFixedDiagonalAdjustmentR8.adjustment F L d n lam hn hLang K hquad e g⁻¹).val*(g).val)=_
  rw [map_mul,SourceUnitaryWholeWordRecognitionR8.inner_embedding,
    correction_embedding F L p d n lam hn hLang K hquad e b k c hc]
  simp only [mul_assoc,inv_mul_cancel_left]

theorem all_matrix_square (x : GeneralLinearGroup (Fin n) L) :
    unitEmbedding e.toRingHom ((SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g).val)*
      matrixAction L (iterateFrobeniusEquiv L p k) b (H*x*H⁻¹)*
        (unitEmbedding e.toRingHom ((SourceUnitaryFixedDiagonalAdjustmentR8.specialLeft F L d n lam hn hLang K hquad e g).val))⁻¹=
      H*(diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc*
        WeightCentralizerFrobeniusPowerR6.ambient (Fin n) L v b (iterateFrobeniusEquiv L p k) x*
          (diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc)⁻¹)*H⁻¹ := by
  rw [specialLeft_embedding F L p d n lam hn hLang K hquad e b k c hc,ambient_eq]
  simpa only [mul_assoc,_root_.mul_inv_rev] using
    conjugator_action H (diagonalMatrix F L p d n lam hn hLang K hquad e b k c hc*permutationUnit L v)
      (matrixAction L (iterateFrobeniusEquiv L p k) b) x

end Unitary

end Feit.SourceSpecialWordMatrixR8
