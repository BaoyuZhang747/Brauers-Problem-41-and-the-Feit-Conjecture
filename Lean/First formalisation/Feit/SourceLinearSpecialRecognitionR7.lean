import Feit.SourceLinearRationalRecognitionR7

/-! The same finite GL conjugator recognizes each actual SL correction.
The determinant-one restriction and literal toGL square have already been
proved; no independent SL Lang statement or action equality is assumed. -/

noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearSpecialRecognitionR7
open Matrix FiniteTorusCharacterFourierR3 FiniteMatrixPrimaryOrbitsR3 SourceScalarDualOrbitsR5
open ScalarLabelWeightedSupportR6 SourceLinearRationalRecognitionR7
open SourceLinearRationalSpecialActionsR6

variable (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (d n : ℕ) [Finite (fixedTorus (scalarFrobenius F L) d)]
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) d) := Fintype.ofFinite _
variable (lam : ScalarLabels L (scalarFrobenius F L) d n) (hn : 0<n)
  (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

theorem field_recognition (sigma : L ≃+* L) (c : fixedTorus (scalarFrobenius F L) 1)
    (hw : ∀x,weight L (scalarFrobenius F L) d n lam
      (c.val*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=weight L (scalarFrobenius F L) d n lam x)
    (tau : F ≃+* F) (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) :
    fieldSpecial F L d n lam hn hLang sigma c hw=
      LinearMatrixConjugationR3.specialLinear (fieldConjugator F L d n lam hn hLang sigma c hw)*
        LinearCoefficientAutomorphismsR3.specialLinear tau := by
  apply MulEquiv.ext
  intro g
  apply SpecialLinearGroup.toGL_injective
  rw [fieldSpecial_toGL,SourceLinearRationalRecognitionR7.field_recognition F L d n lam hn hLang sigma c hw tau hs]
  change fieldConjugator F L d n lam hn hLang sigma c hw *
    MatrixGraphFrobeniusR3.coefficients tau (SpecialLinearGroup.toGL g) *
    (fieldConjugator F L d n lam hn hLang sigma c hw)⁻¹ =
      SpecialLinearGroup.toGL (LinearMatrixConjugationR3.specialLinear
        (fieldConjugator F L d n lam hn hLang sigma c hw) (LinearCoefficientAutomorphismsR3.specialLinear tau g))
  rw [LinearMatrixConjugationR3.toGL_specialLinear]
  have hc : MatrixGraphFrobeniusR3.coefficients tau (SpecialLinearGroup.toGL g)=
      SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear tau g) := by
    apply Units.ext
    rfl
  rw [hc]

theorem graph_recognition (z : fixedTorus (scalarFrobenius F L) 1)
    (hw : ∀x,weight L (scalarFrobenius F L) d n lam (z.val*x⁻¹)=weight L (scalarFrobenius F L) d n lam x) :
    graphSpecial F L d n lam hn hLang z hw=
      LinearMatrixConjugationR3.specialLinear (graphConjugator F L d n lam hn hLang z hw)*
        StandardLinearAutomorphismsR3.graph F (Fin n) := by
  apply MulEquiv.ext
  intro g
  apply SpecialLinearGroup.toGL_injective
  rw [graphSpecial_toGL,SourceLinearRationalRecognitionR7.graph_recognition]
  change graphConjugator F L d n lam hn hLang z hw *
    MatrixGraphFrobeniusR3.inverseTranspose (SpecialLinearGroup.toGL g) *
    (graphConjugator F L d n lam hn hLang z hw)⁻¹ =
      SpecialLinearGroup.toGL (LinearMatrixConjugationR3.specialLinear
        (graphConjugator F L d n lam hn hLang z hw) (StandardLinearAutomorphismsR3.graph F (Fin n) g))
  rw [LinearMatrixConjugationR3.toGL_specialLinear,StandardLinearAutomorphismsR3.toGL_graph]

theorem inverse_field_recognition (sigma : L ≃+* L) (z : fixedTorus (scalarFrobenius F L) 1)
    (hw : ∀x,weight L (scalarFrobenius F L) d n lam
      (z.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma x)=weight L (scalarFrobenius F L) d n lam x)
    (tau : F ≃+* F) (hs : ∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) :
    SourceLinearRationalInverseFieldR7.specialAction F L d n lam hn hLang sigma z hw=
      LinearMatrixConjugationR3.specialLinear (inverseFieldConjugator F L d n lam hn hLang sigma z hw)*
        (StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau) := by
  apply MulEquiv.ext
  intro g
  apply SpecialLinearGroup.toGL_injective
  rw [SourceLinearRationalInverseFieldR7.specialAction_toGL,
    SourceLinearRationalRecognitionR7.inverse_field_recognition F L d n lam hn hLang sigma z hw tau hs]
  change inverseFieldConjugator F L d n lam hn hLang sigma z hw *
    MatrixGraphFrobeniusR3.inverseTranspose (MatrixGraphFrobeniusR3.coefficients tau (SpecialLinearGroup.toGL g)) *
    (inverseFieldConjugator F L d n lam hn hLang sigma z hw)⁻¹ =
      SpecialLinearGroup.toGL (LinearMatrixConjugationR3.specialLinear
        (inverseFieldConjugator F L d n lam hn hLang sigma z hw)
        (StandardLinearAutomorphismsR3.graph F (Fin n) (LinearCoefficientAutomorphismsR3.specialLinear tau g)))
  rw [LinearMatrixConjugationR3.toGL_specialLinear,StandardLinearAutomorphismsR3.toGL_graph]
  have hc : MatrixGraphFrobeniusR3.coefficients tau (SpecialLinearGroup.toGL g)=
      SpecialLinearGroup.toGL (LinearCoefficientAutomorphismsR3.specialLinear tau g) := by
    apply Units.ext
    rfl
  rw [hc]

end Feit.SourceLinearSpecialRecognitionR7
