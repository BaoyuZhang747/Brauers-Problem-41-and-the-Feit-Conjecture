import Feit.SourceLinearCorrectedWordR7
import Feit.SourceLinearRationalInverseFieldR7

/-! Exact recognition of the SAME rational corrected actions as an actual
finite GL conjugation followed by the preferred standard graph/field word.
The conjugator is constructed, not an action-comparison premise. Only the
combined word is asserted to normalize the original rational subgroup. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearRationalRecognitionR7
open Matrix MatrixGraphFrobeniusR3 MatrixPermutationConjugationR3
open FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3 SourceScalarDualOrbitsR5
open ScalarLabelProjectiveCentralizerR6 ScalarLabelWeightedSupportR6
open SourceLinearCorrectedWordR7 SourceLinearRationalActionsR6
open SourceLinearRationalCentralizerR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

section Field
variable (sigma : L ≃+* L) (c : fixedTorus (scalarFrobenius F L) 1)
  (hw : ∀x,weight L (scalarFrobenius F L) d n lam
    (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=weight L (scalarFrobenius F L) d n lam x)

def fieldConjugator : GeneralLinearGroup (Fin n) F :=
  finiteConjugator F L d n lam hn hLang
    (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hw)
    (SourceLinearFrobeniusFieldR6.index_commute F L d n lam sigma c hw) false sigma

theorem field_recognition (tau : F ≃+* F)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) :
    fieldAction F L d n lam hn hLang sigma c hw=
      MulAut.conj (fieldConjugator F L d n lam hn hLang sigma c hw)*coefficients tau := by
  apply MulEquiv.ext
  intro g
  obtain ⟨x,rfl⟩ := (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).surjective g
  rw [field_coordinate]
  symm
  apply finiteWord_coordinate F L d n lam hn hLang
    (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) d n lam sigma c.val hw)
    (SourceLinearFrobeniusFieldR6.index_commute F L d n lam sigma c hw) false sigma tau hs
  exact reindex_units_eq_conjugation L _ (coefficients sigma x.val)

theorem field_word_preserves (tau : F ≃+* F)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) (g : GeneralLinearGroup (Fin n) F) :
    fieldConjugator F L d n lam hn hLang sigma c hw * coefficients tau g *
      (fieldConjugator F L d n lam hn hLang sigma c hw)⁻¹ ∈ rationalGL F L d n lam hn hLang ↔
        g ∈ rationalGL F L d n lam hn hLang := by
  have hh := field_mem F L d n lam hn hLang sigma c hw g
  rw [field_recognition F L d n lam hn hLang sigma c hw tau hs] at hh
  exact hh
end Field

section Graph
variable (z : fixedTorus (scalarFrobenius F L) 1)
  (hw : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x)

def graphConjugator : GeneralLinearGroup (Fin n) F :=
  finiteConjugator F L d n lam hn hLang
    (ScalarLabelGraphPermutationR6.permutation L (scalarFrobenius F L) d n lam z.val hw)
    (SourceLinearFrobeniusGraphR6.index_commute F L d n lam z hw) true (RingEquiv.refl L)

theorem graph_recognition :
    graphAction F L d n lam hn hLang z hw=
      MulAut.conj (graphConjugator F L d n lam hn hLang z hw)*inverseTranspose := by
  apply MulEquiv.ext
  intro g
  obtain ⟨x,rfl⟩ := (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).surjective g
  rw [graph_coordinate]
  symm
  have hh := finiteWord_coordinate F L d n lam hn hLang
    (ScalarLabelGraphPermutationR6.permutation L (scalarFrobenius F L) d n lam z.val hw)
    (SourceLinearFrobeniusGraphR6.index_commute F L d n lam z hw)
    true (RingEquiv.refl L) (RingEquiv.refl F) (fun _ => rfl) x
    (SourceLinearFrobeniusGraphR6.graphOnFixed F L d n lam z hw x)
  apply hh
  exact GeneralLinearCorrectedGraphR6.corrected_conjugation _ L _ x.val

theorem graph_word_preserves (g : GeneralLinearGroup (Fin n) F) :
    graphConjugator F L d n lam hn hLang z hw * inverseTranspose g *
      (graphConjugator F L d n lam hn hLang z hw)⁻¹ ∈ rationalGL F L d n lam hn hLang ↔
        g ∈ rationalGL F L d n lam hn hLang := by
  have hh := graph_mem F L d n lam hn hLang z hw g
  rw [graph_recognition F L d n lam hn hLang z hw] at hh
  exact hh
end Graph

section InverseField
variable (sigma : L ≃+* L) (z : fixedTorus (scalarFrobenius F L) 1)
  (hw : ∀x,weight L (scalarFrobenius F L) d n lam
    (z.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma x)=weight L (scalarFrobenius F L) d n lam x)

def inverseFieldConjugator : GeneralLinearGroup (Fin n) F :=
  finiteConjugator F L d n lam hn hLang
    (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma z.val hw)
    (SourceLinearFrobeniusInverseFieldR7.index_commute F L d n lam sigma z hw) true sigma

theorem inverse_field_recognition (tau : F ≃+* F)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) :
    SourceLinearRationalInverseFieldR7.action F L d n lam hn hLang sigma z hw=
      MulAut.conj (inverseFieldConjugator F L d n lam hn hLang sigma z hw)*
        (inverseTranspose*coefficients tau) := by
  apply MulEquiv.ext
  intro g
  obtain ⟨x,rfl⟩ := (SourceLinearLangChoiceR6.fixedToStandard F L d n lam hn hLang).surjective g
  rw [SourceLinearRationalInverseFieldR7.action_coordinate]
  symm
  apply finiteWord_coordinate F L d n lam hn hLang
    (ScalarLabelInverseFieldR6.inverseIndex L (scalarFrobenius F L) d n lam sigma z.val hw)
    (SourceLinearFrobeniusInverseFieldR7.index_commute F L d n lam sigma z hw) true sigma tau hs
  exact GeneralLinearCorrectedGraphR6.corrected_conjugation _ L _ (coefficients sigma x.val)

theorem inverse_field_word_preserves (tau : F ≃+* F)
    (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) (g : GeneralLinearGroup (Fin n) F) :
    inverseFieldConjugator F L d n lam hn hLang sigma z hw * inverseTranspose (coefficients tau g) *
      (inverseFieldConjugator F L d n lam hn hLang sigma z hw)⁻¹ ∈ rationalGL F L d n lam hn hLang ↔
        g ∈ rationalGL F L d n lam hn hLang := by
  have hh := SourceLinearRationalInverseFieldR7.action_mem F L d n lam hn hLang sigma z hw g
  rw [inverse_field_recognition F L d n lam hn hLang sigma z hw tau hs] at hh
  exact hh
end InverseField

end Feit.SourceLinearRationalRecognitionR7
