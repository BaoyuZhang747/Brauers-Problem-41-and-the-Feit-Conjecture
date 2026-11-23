import Feit.SourceLinearWholeWordWeightsR8
import Feit.SourceLinearOrbitPairedConjugacyR7
import Feit.SourceLinearMixedPairedLowerActionsR7
import Feit.SourceLinearOrbitPairedLowerActionsR7

/-! Original constituent fixedness discharges the whole-word multiplicity
condition internally, then gives rational inverse-dual conjugacy for the
SAME fixed simultaneous parameter. ALL-PAIR and ALL-ORBIT remain distinct. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceLinearWholeWordConjugacyR8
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

include hE2 hrho hchi hsep hGL in
theorem orbit_conjugate (g : (Matrix (Fin n) (Fin n) F)ˣ) (b : Bool) (k : ℕ)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*linear F n b (linearPrimeRing F p k)) chi=chi) :
    ∃ c : fixedTorus (scalarFrobenius F L) 1, ∃ hc : ∀x,ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha x,
    ∃ x : rationalDual F L
      (SourceLinearConcreteDualR7.datum F L (commonLevel n) n alpha hn
        (ScalarLabelOrbitWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha)
        (SourceLinearCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha)) true,
      x*(SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha hn)*x⁻¹=
        ((SourceLinearOrbitPairedActionR7.pairedAction F L p (commonLevel n) n alpha hn b k c hc).dualAction true).symm
          (SourceLinearOrbitSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha hn) := by
  obtain ⟨c,hc⟩ := SourceLinearWholeWordWeightsR8.prime_weight h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g b k hfix
  exact ⟨c,hc,SourceLinearOrbitPairedConjugacyR7.action_conjugate F L p (commonLevel n) n alpha hn b k c hc⟩

include hE2 hrho hchi hsep hGL in
theorem mixed_conjugate (z : fixedTorus (scalarFrobenius F L) 1)
    (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha x)
    (g : (Matrix (Fin n) (Fin n) F)ˣ) (b : Bool) (k : ℕ)
    (hfix : Irr.automorphism (LinearMatrixConjugationR3.specialLinear g*linear F n b (linearPrimeRing F p k)) chi=chi) :
    ∃ c : fixedTorus (scalarFrobenius F L) 1, ∃ hc : ∀x,ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=ScalarLabelWeightedSupportR6.weight L (scalarFrobenius F L) (commonLevel n) n alpha x,
    ∃ x : rationalDual F L
      (SourceLinearConcreteDualR7.datum F L (commonLevel n) n alpha hn
        (ScalarLabelAllGraphWeightsR6.sourceWeights L (scalarFrobenius F L) (commonLevel n) n alpha z.val hgraph)
        (SourceLinearCentralizerLangR7.graph_fibers F L (commonLevel n) n alpha z.val hgraph)) true,
      x*(SourceLinearSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha z hgraph hn)*x⁻¹=
        ((SourceLinearMixedPairedActionR7.pairedAction F L p (commonLevel n) n alpha hn z hgraph b k c hc).dualAction true).symm
          (SourceLinearSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha z hgraph hn) := by
  obtain ⟨c,hc⟩ := SourceLinearWholeWordWeightsR8.prime_weight h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi g b k hfix
  exact ⟨c,hc,SourceLinearMixedPairedActionR7.action_conjugate F L p (commonLevel n) n alpha hn z hgraph b k c hc⟩

end Feit.SourceLinearWholeWordConjugacyR8
