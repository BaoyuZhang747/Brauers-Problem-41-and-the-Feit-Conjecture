import Feit.SourceLinearConstituentDegreeOneR7
import Feit.SourceLinearRationalInverseFieldR7
import Feit.SourceGraphFieldConstituentWeightsR6

/-! Original published GL rho and its actual fixed SL constituent give
genuine degree-one corrections and actions on the SAME rational GL/SL
subgroups. No weight, ambient fixedness or action-comparison premise is
introduced. Combined graph-field fixedness is consumed directly, without
assuming either factor fixed. Preferred-word recognition is separate. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearOriginalRationalActionsR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open FiniteTorusCharacterFourierR3 NormalizedLinearSourceCharacterInterfaceR6
open ScalarLabelWeightedSupportR6 SourceLinearRationalCentralizerR6
open SourceLinearRationalActionsR6 SourceLinearRationalSpecialActionsR6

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
theorem coefficients_action (g : (Matrix (Fin n) (Fin n) F)ˣ) (tau : F ≃+* F)
    (hfix : Irr.automorphism
      (LinearMatrixConjugationR3.specialLinear g*LinearCoefficientAutomorphismsR3.specialLinear tau)
      chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) ∧
      ∃ c : fixedTorus (scalarFrobenius F L) 1,
      ∃ hw : ∀x,weight L (scalarFrobenius F L) (commonLevel n) n alpha
        (c.val*Units.mapEquiv sigma.toMulEquiv x)=weight L (scalarFrobenius F L) (commonLevel n) n alpha x,
      fieldAction F L (commonLevel n) n alpha hn hLang sigma c hw
        (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang)=
          scalarPoint F L (commonLevel n) n alpha hn hLang c⁻¹*
            SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang ∧
      (∀x:GeneralLinearGroup (Fin n) F,
        fieldAction F L (commonLevel n) n alpha hn hLang sigma c hw x∈rationalGL F L (commonLevel n) n alpha hn hLang ↔
          x∈rationalGL F L (commonLevel n) n alpha hn hLang) ∧
      (∀x:SpecialLinearGroup (Fin n) F,
        fieldSpecial F L (commonLevel n) n alpha hn hLang sigma c hw x∈rationalSL F L (commonLevel n) n alpha hn hLang ↔
          x∈rationalSL F L (commonLevel n) n alpha hn hLang) := by
  obtain ⟨sigma,hs,c,hw⟩ := SourceLinearConstituentDegreeOneR7.coefficients_weight
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  exact ⟨sigma,hs,c,hw,field_sourcePoint F L (commonLevel n) n alpha hn hLang sigma c hw,
    field_mem F L (commonLevel n) n alpha hn hLang sigma c hw,
    fieldSpecial_mem F L (commonLevel n) n alpha hn hLang sigma c hw⟩

include hE2 hrho hchi hsep hGL in
theorem graph_action (g : (Matrix (Fin n) (Fin n) F)ˣ)
    (hfix : Irr.automorphism
      (LinearMatrixConjugationR3.specialLinear g*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi) :
    ∃ z : fixedTorus (scalarFrobenius F L) 1,
      ∃ hw : ∀x,weight L (scalarFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=
        weight L (scalarFrobenius F L) (commonLevel n) n alpha x,
      graphAction F L (commonLevel n) n alpha hn hLang z hw
        (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang)=
          scalarPoint F L (commonLevel n) n alpha hn hLang z⁻¹*
            SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang ∧
      (∀x:GeneralLinearGroup (Fin n) F,
        graphAction F L (commonLevel n) n alpha hn hLang z hw x∈rationalGL F L (commonLevel n) n alpha hn hLang ↔
          x∈rationalGL F L (commonLevel n) n alpha hn hLang) ∧
      (∀x:SpecialLinearGroup (Fin n) F,
        graphSpecial F L (commonLevel n) n alpha hn hLang z hw x∈rationalSL F L (commonLevel n) n alpha hn hLang ↔
          x∈rationalSL F L (commonLevel n) n alpha hn hLang) := by
  obtain ⟨z,hw⟩ := SourceLinearConstituentDegreeOneR7.graph_weight
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g hfix
  exact ⟨z,hw,graph_sourcePoint F L (commonLevel n) n alpha hn hLang z hw,
    graph_mem F L (commonLevel n) n alpha hn hLang z hw,
    graphSpecial_mem F L (commonLevel n) n alpha hn hLang z hw⟩

include hE2 hrho hchi hsep hGL in
theorem inverse_field_action (g : (Matrix (Fin n) (Fin n) F)ˣ) (tau : F ≃+* F)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*
      (StandardLinearAutomorphismsR3.graph F (Fin n)*LinearCoefficientAutomorphismsR3.specialLinear tau)) chi=chi) :
    ∃ sigma : L ≃+* L, (∀x,sigma (algebraMap F L x)=algebraMap F L (tau x)) ∧
      ∃ z : fixedTorus (scalarFrobenius F L) 1,
      ∃ hw : ∀x,weight L (scalarFrobenius F L) (commonLevel n) n alpha
        (z.val*ScalarLabelInverseFieldR6.inverseUnitAction L sigma x)=
          weight L (scalarFrobenius F L) (commonLevel n) n alpha x,
      SourceLinearRationalInverseFieldR7.action F L (commonLevel n) n alpha hn hLang sigma z hw
        (SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang)=
          scalarPoint F L (commonLevel n) n alpha hn hLang z⁻¹*
            SourceLinearLangChoiceR6.sourcePoint F L (commonLevel n) n alpha hn hLang ∧
      (∀x:GeneralLinearGroup (Fin n) F,
        SourceLinearRationalInverseFieldR7.action F L (commonLevel n) n alpha hn hLang sigma z hw x∈
          rationalGL F L (commonLevel n) n alpha hn hLang ↔x∈rationalGL F L (commonLevel n) n alpha hn hLang) ∧
      (∀x:SpecialLinearGroup (Fin n) F,
        SourceLinearRationalInverseFieldR7.specialAction F L (commonLevel n) n alpha hn hLang sigma z hw x∈
          rationalSL F L (commonLevel n) n alpha hn hLang ↔x∈rationalSL F L (commonLevel n) n alpha hn hLang) := by
  obtain ⟨sigma,hs,z,hw⟩ := SourceGraphFieldConstituentWeightsR6.Linear.weight
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g tau hfix
  exact ⟨sigma,hs,z,hw,SourceLinearRationalInverseFieldR7.sourcePoint_action F L (commonLevel n) n alpha hn hLang sigma z hw,
    SourceLinearRationalInverseFieldR7.action_mem F L (commonLevel n) n alpha hn hLang sigma z hw,
    SourceLinearRationalInverseFieldR7.specialAction_mem F L (commonLevel n) n alpha hn hLang sigma z hw⟩

end Feit.SourceLinearOriginalRationalActionsR7
