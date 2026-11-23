import Feit.SourceLinearOriginalRationalActionsR7
import Feit.SourceLinearSpecialRecognitionR7

/-! Original published rho and its actual fixed SL constituent produce
an actual finite GL conjugator for the preferred standard outer word.
The corrected word preserves the SAME rational L/M and sends the SAME
source point to its genuine inverse scalar multiple. Neither the inner
factor nor the uncorrected word is asserted to normalize L separately. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearOriginalRecognizedActionsR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusCharacterFourierR3 NormalizedLinearSourceCharacterInterfaceR6
open SourceLinearRationalCentralizerR6 SourceLinearRationalActionsR6
open MatrixGraphFrobeniusR3

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F))
  (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

include hE2 hrho hchi hsep hGL in
theorem coefficients_word (g : (Matrix (Fin n) (Fin n) F)ˣ) (tau : F ≃+* F)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*LinearCoefficientAutomorphismsR3.specialLinear tau) chi=chi) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1,
      ∃ t : GeneralLinearGroup (Fin n) F,
      ((MulAut.conj t*coefficients tau) : MulAut (GeneralLinearGroup (Fin n) F)) (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang)=
        scalarPoint F L (commonLevel n) n alpha hn hLang z⁻¹*SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang ∧
      (∀x:GeneralLinearGroup (Fin n) F,
        ((MulAut.conj t*coefficients tau) : MulAut (GeneralLinearGroup (Fin n) F)) x∈rationalGL F L (commonLevel n) n alpha hn hLang ↔x∈rationalGL F L (commonLevel n) n alpha hn hLang) ∧
      (∀x:SpecialLinearGroup (Fin n) F,
        ((LinearMatrixConjugationR3.specialLinear t*LinearCoefficientAutomorphismsR3.specialLinear tau) : MulAut (SpecialLinearGroup (Fin n) F)) x∈rationalSL F L (commonLevel n) n alpha hn hLang ↔x∈rationalSL F L (commonLevel n) n alpha hn hLang) := by
  obtain ⟨sigma,hs,z,hw,hpoint,hL,hM⟩ := SourceLinearOriginalRationalActionsR7.coefficients_action
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang g tau hfix
  refine ⟨z,SourceLinearRationalRecognitionR7.fieldConjugator F L (commonLevel n) n alpha hn hLang sigma z hw,?_,?_,?_⟩
  · rw [← SourceLinearRationalRecognitionR7.field_recognition F L (commonLevel n) n alpha hn hLang sigma z hw tau hs]
    exact hpoint
  · rw [← SourceLinearRationalRecognitionR7.field_recognition F L (commonLevel n) n alpha hn hLang sigma z hw tau hs]
    exact hL
  · rw [← SourceLinearSpecialRecognitionR7.field_recognition F L (commonLevel n) n alpha hn hLang sigma z hw tau hs]
    exact hM

include hE2 hrho hchi hsep hGL in
theorem graph_word (g : (Matrix (Fin n) (Fin n) F)ˣ)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1,
      ∃ t : GeneralLinearGroup (Fin n) F,
      ((MulAut.conj t*inverseTranspose) : MulAut (GeneralLinearGroup (Fin n) F)) (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang)=
        scalarPoint F L (commonLevel n) n alpha hn hLang z⁻¹*SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang ∧
      (∀x:GeneralLinearGroup (Fin n) F,
        ((MulAut.conj t*inverseTranspose) : MulAut (GeneralLinearGroup (Fin n) F)) x∈rationalGL F L (commonLevel n) n alpha hn hLang ↔x∈rationalGL F L (commonLevel n) n alpha hn hLang) ∧
      (∀x:SpecialLinearGroup (Fin n) F,
        ((LinearMatrixConjugationR3.specialLinear t*StandardLinearAutomorphismsR3.graph F (Fin n)) : MulAut (SpecialLinearGroup (Fin n) F)) x∈rationalSL F L (commonLevel n) n alpha hn hLang ↔x∈rationalSL F L (commonLevel n) n alpha hn hLang) := by
  obtain ⟨z,hw,hpoint,hL,hM⟩ := SourceLinearOriginalRationalActionsR7.graph_action
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang g hfix
  refine ⟨z,SourceLinearRationalRecognitionR7.graphConjugator F L (commonLevel n) n alpha hn hLang z hw,?_,?_,?_⟩
  · rw [← SourceLinearRationalRecognitionR7.graph_recognition F L (commonLevel n) n alpha hn hLang z hw]
    exact hpoint
  · rw [← SourceLinearRationalRecognitionR7.graph_recognition F L (commonLevel n) n alpha hn hLang z hw]
    exact hL
  · rw [← SourceLinearSpecialRecognitionR7.graph_recognition F L (commonLevel n) n alpha hn hLang z hw]
    exact hM

include hE2 hrho hchi hsep hGL in
theorem inverse_field_word (g : (Matrix (Fin n) (Fin n) F)ˣ) (tau : F ≃+* F)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*(StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau)) chi=chi) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1,
      ∃ t : GeneralLinearGroup (Fin n) F,
      ((MulAut.conj t*(inverseTranspose*coefficients tau)) : MulAut (GeneralLinearGroup (Fin n) F)) (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang)=
        scalarPoint F L (commonLevel n) n alpha hn hLang z⁻¹*SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang ∧
      (∀x:GeneralLinearGroup (Fin n) F,
        ((MulAut.conj t*(inverseTranspose*coefficients tau)) : MulAut (GeneralLinearGroup (Fin n) F)) x∈rationalGL F L (commonLevel n) n alpha hn hLang ↔x∈rationalGL F L (commonLevel n) n alpha hn hLang) ∧
      (∀x:SpecialLinearGroup (Fin n) F,
        ((LinearMatrixConjugationR3.specialLinear t*(StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau)) : MulAut (SpecialLinearGroup (Fin n) F)) x∈rationalSL F L (commonLevel n) n alpha hn hLang ↔x∈rationalSL F L (commonLevel n) n alpha hn hLang) := by
  obtain ⟨sigma,hs,z,hw,hpoint,hL,hM⟩ := SourceLinearOriginalRationalActionsR7.inverse_field_action
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang g tau hfix
  refine ⟨z,SourceLinearRationalRecognitionR7.inverseFieldConjugator F L (commonLevel n) n alpha hn hLang sigma z hw,?_,?_,?_⟩
  · rw [← SourceLinearRationalRecognitionR7.inverse_field_recognition F L (commonLevel n) n alpha hn hLang sigma z hw tau hs]
    exact hpoint
  · rw [← SourceLinearRationalRecognitionR7.inverse_field_recognition F L (commonLevel n) n alpha hn hLang sigma z hw tau hs]
    exact hL
  · rw [← SourceLinearSpecialRecognitionR7.inverse_field_recognition F L (commonLevel n) n alpha hn hLang sigma z hw tau hs]
    exact hM

end Feit.SourceLinearOriginalRecognizedActionsR7
