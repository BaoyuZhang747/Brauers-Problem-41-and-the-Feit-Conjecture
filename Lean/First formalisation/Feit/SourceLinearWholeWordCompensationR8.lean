import Feit.SourceLinearWholeWordConjugacyR8
import Feit.SourceLinearWholeWordRecognitionR8

/-! Original constituent fixedness gives one actual scalar correction,
the SAME-h rational inner compensator, exact compensated fixedness and
inverse-dual conjugacy for the SAME simultaneous parameter. No multiplicity,
action comparison or lower membership is assumed for the caller. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearWholeWordCompensationR8
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 SourcePacketCriterionR6
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 SourceOptionalWordActionR8
open SourceFullGreenDomainR6 SourceScalarDomainLabelsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

open NormalizedLinearSourceCharacterInterfaceR6
variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
variable (hGL : FullGreenCharacterFormulaInputR4.LinearCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.LinearFormulaInjectivityInput h hb hJordan)
  (F L : Type) [Field F] [Finite F] [Field L]
  [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : LinearSourceMap F L p psi (actualLinearTorusCoordinates F L))
  (hE2 : LinearPublishedEvaluation F L p psi h hb hJordan (actualLinearTorusCoordinates F L) U)
  (n : ℕ) (hn : 0<n) (alpha : LinearScalarLabels F L n)
  (rho : Irr (Matrix (Fin n) (Fin n) F)ˣ) (hrho : rho=U.character n hn alpha)
  (chi : Irr (SpecialLinearGroup (Fin n) F)) (hchi : Irr.LiesAbove SpecialLinearGroup.toGL chi rho)

open ClassicalBlockRationalDLInterfaceR7
local instance torusFintype : Fintype (fixedTorus (scalarFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

variable [Algebra (ZMod p) F]

variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)

include hE2 hrho hchi hsep hGL in
theorem orbit_data (g : (Matrix (Fin n) (Fin n) F)ˣ) (b : Bool) (k : ℕ)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*linear F n b (linearPrimeRing F p k)) chi=chi) :
    ∃ c : fixedTorus (scalarFrobenius F L) 1, ∃ hc : ∀x,ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha x,
    ∃ correction : GeneralLinearGroup (Fin n) F,
      (SourceLinearOrbitPairedLowerActionsR7.standardAction F L p (commonLevel n) n alpha hn b k c hc hLang=LinearMatrixConjugationR3.specialLinear (correction)*linear F n b (linearPrimeRing F p k)) ∧
      (Irr.automorphism (LinearMatrixConjugationR3.specialLinear (g*correction⁻¹)*(SourceLinearOrbitPairedLowerActionsR7.standardAction F L p (commonLevel n) n alpha hn b k c hc hLang)) chi=chi) ∧
    ∃ x : rationalDual F L
      (SourceLinearConcreteDualR7.datum F L (commonLevel n) n alpha hn
        (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha)
        (SourceLinearCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha)) true,
      x*(SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha hn)*x⁻¹=
        ((SourceLinearOrbitPairedActionR7.pairedAction F L p (commonLevel n) n alpha hn b k c hc).dualAction true).symm
          (SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha hn) := by
  obtain ⟨c,hc⟩ := SourceLinearWholeWordWeightsR8.prime_weight h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g b k hfix
  refine ⟨c,hc,SourceLinearWholeWordRecognitionR8.inner F L p (commonLevel n) n alpha hn b k c hc hLang,?_,?_,?_⟩
  · exact SourceLinearWholeWordRecognitionR8.orbit_recognition F L p (commonLevel n) n alpha hn b k c hc hLang (linearPrimeRing F p k) (linearPrimeRing_extension F L p k)
  · exact SourceLinearWholeWordRecognitionR8.orbit_fixed F L p (commonLevel n) n alpha hn b k c hc hLang (linearPrimeRing F p k) (linearPrimeRing_extension F L p k) g chi hfix
  · exact SourceLinearOrbitPairedConjugacyR7.action_conjugate
      F L p (commonLevel n) n alpha hn b k c hc

include hE2 hrho hchi hsep hGL in
theorem mixed_data (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha x)
    (g : (Matrix (Fin n) (Fin n) F)ˣ) (b : Bool) (k : ℕ)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*linear F n b (linearPrimeRing F p k)) chi=chi) :
    ∃ c : fixedTorus (scalarFrobenius F L) 1, ∃ hc : ∀x,ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha x,
    ∃ correction : GeneralLinearGroup (Fin n) F,
      (SourceLinearMixedPairedLowerActionsR7.standardAction F L p (commonLevel n) n alpha hn z hgraph b k c hc hLang=LinearMatrixConjugationR3.specialLinear (correction)*linear F n b (linearPrimeRing F p k)) ∧
      (Irr.automorphism (LinearMatrixConjugationR3.specialLinear (g*correction⁻¹)*(SourceLinearMixedPairedLowerActionsR7.standardAction F L p (commonLevel n) n alpha hn z hgraph b k c hc hLang)) chi=chi) ∧
    ∃ x : rationalDual F L
      (SourceLinearConcreteDualR7.datum F L (commonLevel n) n alpha hn
        (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha z.val hgraph)
        (SourceLinearCentralizerLangR7.graph_fibers F L (commonLevel n) n alpha z.val hgraph)) true,
      x*(SourceLinearSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha z hgraph hn)*x⁻¹=
        ((SourceLinearMixedPairedActionR7.pairedAction F L p (commonLevel n) n alpha hn z hgraph b k c hc).dualAction true).symm
          (SourceLinearSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha z hgraph hn) := by
  obtain ⟨c,hc⟩ := SourceLinearWholeWordWeightsR8.prime_weight h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g b k hfix
  refine ⟨c,hc,SourceLinearWholeWordRecognitionR8.inner F L p (commonLevel n) n alpha hn b k c hc hLang,?_,?_,?_⟩
  · exact SourceLinearWholeWordRecognitionR8.mixed_recognition F L p (commonLevel n) n alpha hn b k c hc hLang (linearPrimeRing F p k) (linearPrimeRing_extension F L p k) z hgraph
  · exact SourceLinearWholeWordRecognitionR8.mixed_fixed F L p (commonLevel n) n alpha hn b k c hc hLang (linearPrimeRing F p k) (linearPrimeRing_extension F L p k) z hgraph g chi hfix
  · exact SourceLinearMixedPairedActionR7.action_conjugate
      F L p (commonLevel n) n alpha hn z hgraph b k c hc

end Feit.SourceLinearWholeWordCompensationR8
