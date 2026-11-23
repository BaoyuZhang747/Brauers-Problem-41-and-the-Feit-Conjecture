import Feit.MatrixGraphFieldWordR7
import Feit.LangCorrectedActionRecognitionR7
import Feit.SourceLinearLangChoiceR6

/-! The actual finite inner conjugator for a permutation-corrected
graph-field word in the SAME original Lang coordinates. Its rationality
is proved from literal index commutation. No normalizer membership for
either factor of the resulting word is inferred separately. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearCorrectedWordR7
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3 SourceScalarDualOrbitsR5
open ScalarLabelProjectiveCentralizerR6 SourceLinearFrobeniusCentralizerR6
open SourceLinearFixedReindexR6 FiniteClassicalLangStatementR6 LangFixedTransporterR3
open PermutationMatrixAutomorphismsR7 MatrixGraphFieldWordR7

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : LinearStatement F L)
  (u : Equiv.Perm (Index L (scalarFrobenius F L) d n lam))
  (hu : Function.Commute (frobeniusIndex F L d n lam) u)
  (b : Bool) (sigma : L ≃+* L)

def correctionMatrix : GeneralLinearGroup (Fin n) L :=
  reindexGL F L d n lam (permutationUnit L u)

theorem word_frobenius : Function.Commute (linearFrobenius F L n) (word (Fin n) L b sigma) := by
  apply word_commute_coefficients
  intro x
  simp only [FiniteFieldFixedMatricesR3.qFrobeniusEquiv_apply,map_pow]

theorem word_permutation_fixed :
    word (Fin n) L b sigma (permutation F L d n lam)=permutation F L d n lam := by
  unfold permutation reindexGL
  rw [word_reindex,word_permutation]

theorem correctionMatrix_fixed :
    linearFrobenius F L n (correctionMatrix F L d n lam u)=correctionMatrix F L d n lam u := by
  change coefficients (FiniteFieldFixedMatricesR3.qFrobeniusEquiv F L)
    (reindexGL F L d n lam (permutationUnit L u))=_
  rw [← reindexGL_coefficients,coefficients_permutation]
  rfl

include hu in
theorem correctionMatrix_commute :
    Commute (permutation F L d n lam) (correctionMatrix F L d n lam u) := by
  have hp : Commute (frobeniusIndex F L d n lam) u := by
    apply Equiv.ext
    exact hu
  exact (permutation_commute L _ _ hp).map (reindexGL F L d n lam).toMonoidHom

def fixedConjugator : StandardLinearFixedPointsR6.fixedGL F L n :=
  LangCorrectedActionRecognitionR7.fixedConjugator (linearFrobenius F L n)
    (word (Fin n) L b sigma) (permutation F L d n lam) (correctionMatrix F L d n lam u)
    (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang)
    (SourceLinearLangChoiceR6.conjugator_spec F L d n lam hn hLang)
    (word_frobenius F L n b sigma)
    (word_permutation_fixed F L d n lam b sigma)
    (correctionMatrix_fixed F L d n lam u)
    (correctionMatrix_commute F L d n lam u hu)

def finiteConjugator : GeneralLinearGroup (Fin n) F :=
  (StandardLinearFixedPointsR6.equiv F L n).symm (fixedConjugator F L d n lam hn hLang u hu b sigma)

theorem finiteConjugator_embedding :
    FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
      (finiteConjugator F L d n lam hn hLang u hu b sigma)=
        SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang * correctionMatrix F L d n lam u *
          (word (Fin n) L b sigma (SourceLinearLangChoiceR6.conjugator F L d n lam hn hLang))⁻¹ := by
  exact congrArg (fun x:StandardLinearFixedPointsR6.fixedGL F L n => x.val)
    ((StandardLinearFixedPointsR6.equiv F L n).apply_symm_apply
      (fixedConjugator F L d n lam hn hLang u hu b sigma))

def finiteWord (tau : F ≃+* F) : MulAut (GeneralLinearGroup (Fin n) F) :=
  MulAut.conj (finiteConjugator F L d n lam hn hLang u hu b sigma) * word (Fin n) F b tau

theorem finiteWord_coordinate (tau : F ≃+* F)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x))
    (g g' : fixedSubgroup (corrected F L d n lam))
    (hg : g'.val=permutationUnit L u * word _ L b sigma g.val * (permutationUnit L u)⁻¹) :
    finiteWord F L d n lam hn hLang u hu b sigma tau
      (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang g)=
        SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang g' := by
  apply FiniteFieldFixedMatricesR3.unitEmbedding_injective (algebraMap F L)
  change FiniteFieldFixedMatricesR3.unitEmbedding (algebraMap F L)
    (finiteConjugator F L d n lam hn hLang u hu b sigma *
      word (Fin n) F b tau (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang g) *
        (finiteConjugator F L d n lam hn hLang u hu b sigma)⁻¹)=_
  rw [map_mul,map_mul,map_inv,finiteConjugator_embedding,word_embedding _ L F (algebraMap F L) b tau sigma hs,
    SourceLinearLangChoiceR6.fixedToStandard_embedding,SourceLinearLangChoiceR6.fixedToStandard_embedding,hg]
  simp only [map_mul,map_inv]
  have hwr : word (Fin n) L b sigma (reindexGL F L d n lam g.val)=
      reindexGL F L d n lam (word _ L b sigma g.val) :=
    word_reindex _ L (indexEquiv F L d n lam) b sigma g.val
  rw [← hwr]
  simp only [correctionMatrix,LangCorrectedActionRecognitionR7.conjugator,
    map_mul,map_inv,_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_left]

end Feit.SourceLinearCorrectedWordR7
