import Feit.SourceUnitaryWholeWordConjugacyR8
import Feit.SourceUnitaryWholeWordRecognitionR8

/-! Original constituent fixedness gives one actual scalar correction,
the SAME-h rational inner compensator, exact compensated fixedness and
inverse-dual conjugacy for the SAME simultaneous parameter. No multiplicity,
action comparison or lower membership is assumed for the caller. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Feit.SourceUnitaryWholeWordCompensationR8
open Matrix ActualSourceScalarLabelsR5 FiniteTorusCharacterFourierR3 FiniteTorusDualLabelsR3
open FiniteMatrixPrimaryOrbitsR3 FiniteUnitaryEigenKernelProfilesR3 SourcePacketCriterionR6
open ScalarLabelPointExtensionR6 ScalarLabelWeightedSupportR6 SourceOptionalWordActionR8
open SourceFullGreenDomainR6 SourceScalarDomainLabelsR6
open CenteredStandardUnitaryGroupR3 CenteredStandardSpecialUnitaryR3
open CenteredUnitaryScalarCentralizerR3 StandardUnitaryDeterminantQuotientR3

open NormalizedUnitarySourceCharacterInterfaceR6
local instance specialFinite (F K : Type) [Field F] [Finite F] [Field K] [Algebra F K]
    (hquad : Module.finrank F K=2) (n : ℕ) : Finite (standardSU F K hquad n) := by
  let : Finite K := QuadraticFiniteFieldTraceOneR2.finite_extension F K hquad
  infer_instance

variable (h : HallLittlewoodIntegralBasisInputR3.NormalizationDivisibilityInput)
  (hb : HallLittlewoodIntegralBasisInputR3.IntegralBasisInput h)
  (hJordan : NilpotentJordanBasisInputR3.NilpotentJordanBasisInput.{0,0})
  (hGU : FullGreenCharacterFormulaInputR4.UnitaryCharacterFormulaInput h hb hJordan)
  (hsep : FullGreenFormulaClassificationInputR5.UnitaryFormulaInjectivityInput h hb hJordan)
  (F K L : Type) [Field F] [Finite F] [Field K] [Algebra F K]
  [Field L] [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed L]
  (hquad : Module.finrank F K=2) (e : K →ₐ[F] L)
  (hGrove : FiniteHermitianIsometryStatementR6.Statement F K hquad)
  (p : ℕ) [Fact p.Prime] [CharP L p]
  (psi : SourceFiniteFieldConventionR5.Convention L p)
  (U : UnitarySourceMap F K L hquad e p psi (actualUnitaryTorusCoordinates F K L hquad e hGrove))
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan
    (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n)) (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)

open ClassicalBlockRationalDLInterfaceR7
local instance torusFintype : Fintype (fixedTorus (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

variable [Algebra (ZMod p) K]

variable (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)

include hE2 hrho hchi hsep hGU in
theorem orbit_data (g : standardGU F K hquad n) (b : Bool) (k : ℕ)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*unitary F K hquad n b (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k)) chi=chi) :
    ∃ c : fixedTorus (inverseFrobenius F L) 1, ∃ hc : ∀x,ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha x,
    ∃ correction : standardGU F K hquad n,
      (SourceUnitaryOrbitPairedLowerActionsR7.standardAction F L p (commonLevel n) n alpha hn b k c hc hLang K hquad e=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (correction)*unitary F K hquad n b (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k)) ∧
      (Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g*correction⁻¹)*(SourceUnitaryOrbitPairedLowerActionsR7.standardAction F L p (commonLevel n) n alpha hn b k c hc hLang K hquad e)) chi=chi) ∧
    ∃ x : rationalDual F L
      (SourceUnitaryConcreteDualR7.datum F L (commonLevel n) n alpha hn
        (ScalarLabelOrbitWeightsR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha)
        (SourceUnitaryCentralizerLangR7.orbit_fibers F L (commonLevel n) n alpha)) true,
      x*(SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha hn)*x⁻¹=
        ((SourceUnitaryOrbitPairedActionR7.pairedAction F L p (commonLevel n) n alpha hn b k c hc).dualAction true).symm
          (SourceUnitaryOrbitSimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha hn) := by
  obtain ⟨c,hc⟩ := SourceUnitaryWholeWordWeightsR8.prime_weight h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g b k hfix
  refine ⟨c,hc,SourceUnitaryWholeWordRecognitionR8.inner F L p (commonLevel n) n alpha hn b k c hc hLang K hquad e,?_,?_,?_⟩
  · exact SourceUnitaryWholeWordRecognitionR8.orbit_recognition F L p (commonLevel n) n alpha hn b k c hc hLang K hquad e (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) (UnitaryPrimeWordEmbeddingR7.primeRing_extension F K hquad p L e k)
  · exact SourceUnitaryWholeWordRecognitionR8.orbit_fixed F L p (commonLevel n) n alpha hn b k c hc hLang K hquad e (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) (UnitaryPrimeWordEmbeddingR7.primeRing_extension F K hquad p L e k) g chi hfix
  · exact SourceUnitaryOrbitPairedConjugacyR7.action_conjugate
      F L p (commonLevel n) n alpha hn b k c hc

include hE2 hrho hchi hsep hGU in
theorem mixed_data (z : fixedTorus (inverseFrobenius F L) 1)
    (hgraph : ∀x,ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha (z.val*x⁻¹)=ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha x)
    (g : standardGU F K hquad n) (b : Bool) (k : ℕ)
    (hfix : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n g*unitary F K hquad n b (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k)) chi=chi) :
    ∃ c : fixedTorus (inverseFrobenius F L) 1, ∃ hc : ∀x,ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha
        (c.val*ScalarLabelOptionalFieldR7.unitAction L b (iterateFrobeniusEquiv L p k) x)=ScalarLabelWeightedSupportR6.weight L (inverseFrobenius F L) (commonLevel n) n alpha x,
    ∃ correction : standardGU F K hquad n,
      (SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p (commonLevel n) n alpha hn z hgraph b k c hc hLang K hquad e=StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (correction)*unitary F K hquad n b (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k)) ∧
      (Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n (g*correction⁻¹)*(SourceUnitaryMixedPairedLowerActionsR7.standardAction F L p (commonLevel n) n alpha hn z hgraph b k c hc hLang K hquad e)) chi=chi) ∧
    ∃ x : rationalDual F L
      (SourceUnitaryConcreteDualR7.datum F L (commonLevel n) n alpha hn
        (ScalarLabelAllGraphWeightsR6.sourceWeights L (inverseFrobenius F L) (commonLevel n) n alpha z.val hgraph)
        (SourceUnitaryCentralizerLangR7.graph_fibers F L (commonLevel n) n alpha z.val hgraph)) true,
      x*(SourceUnitarySimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha z hgraph hn)*x⁻¹=
        ((SourceUnitaryMixedPairedActionR7.pairedAction F L p (commonLevel n) n alpha hn z hgraph b k c hc).dualAction true).symm
          (SourceUnitarySimultaneousDualR7.lowerParameter F L p (commonLevel n) n alpha z hgraph hn) := by
  obtain ⟨c,hc⟩ := SourceUnitaryWholeWordWeightsR8.prime_weight h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi g b k hfix
  refine ⟨c,hc,SourceUnitaryWholeWordRecognitionR8.inner F L p (commonLevel n) n alpha hn b k c hc hLang K hquad e,?_,?_,?_⟩
  · exact SourceUnitaryWholeWordRecognitionR8.mixed_recognition F L p (commonLevel n) n alpha hn b k c hc hLang K hquad e (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) (UnitaryPrimeWordEmbeddingR7.primeRing_extension F K hquad p L e k) z hgraph
  · exact SourceUnitaryWholeWordRecognitionR8.mixed_fixed F L p (commonLevel n) n alpha hn b k c hc hLang K hquad e (UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k) (UnitaryPrimeWordEmbeddingR7.primeRing_extension F K hquad p L e k) z hgraph g chi hfix
  · exact SourceUnitaryMixedPairedActionR7.action_conjugate
      F L p (commonLevel n) n alpha hn z hgraph b k c hc

end Feit.SourceUnitaryWholeWordCompensationR8
