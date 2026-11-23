import Feit.SourceLinearGraphFieldStabilityR6
import Feit.StandardLinearGraphPresentArithmeticR7

/-! Actual pure-graph stabilizer membership derives both original compensating
words. The field projection's canonical prime exponent then preserves the
SAME graph-chosen all-pair GL/SL centralizer on every coefficient algebra.
Orbit commutation is derived from source multiplicities by the reused theorem;
no commuting-pair, field stability or full-orbit replacement premise is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
namespace Feit.SourceLinearPureGraphFieldR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedLinearSourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceLinearGraphDatumR6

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

variable [Algebra (ZMod p) F]
  (hKL : StandardLinearQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (SpecialLinearGroup (Fin n) F)]
  [hSimple : IsSimpleGroup (StandardLinearQuotientGenerationInputR3.centralQuotient F (Fin n))]
  (h3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (hgraph : StandardLinearStabilizerImageR7.projection F (Fin n) (StandardLinearAutomorphismsR3.graph F (Fin n))∈
    StandardLinearStabilizerImageR7.image F (Fin n) chi)
local notation "r0" => Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL (by simpa using h3) chi)
local notation "k0" => f/r0
local notation "TAU" => ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k0).toRingEquiv

local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (scalarFrobenius F L) (commonLevel n)) := Fintype.ofFinite _


include hE2 hrho hchi hsep hGL hKL hPerfect hSimple hgraph hq h3 in
theorem field_projection_stabilize : 0<k0 ∧ k0*r0=f ∧
    ∃ (gGamma : GeneralLinearGroup (Fin n) F),
    ∃ (hfixGamma : Irr.automorphism
      (LinearMatrixConjugationR3.specialLinear gGamma*StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi),
    ∃ sigma : L ≃+* L, (∀x,sigma (algebraMap F L x)=algebraMap F L (TAU x)) ∧
    ∃ c : Lˣ, ∃ hfield : ∀x,weight L (scalarFrobenius F L) (commonLevel n) n alpha
      (c*ScalarLabelFieldCentralizerR6.unitAction L sigma x)=
      weight L (scalarFrobenius F L) (commonLevel n) n alpha x,
    (ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) (commonLevel n) n alpha sigma c hfield
      (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) (commonLevel n) n alpha)=
      GeneralLinearGroup.scalar (Index L (scalarFrobenius F L) (commonLevel n) n alpha) c⁻¹*
        ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) (commonLevel n) n alpha) ∧
    (∀x:GeneralLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L,
      ScalarLabelFieldCentralizerR6.corrected L (scalarFrobenius F L) (commonLevel n) n alpha sigma c hfield x∈
        GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
        x∈GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) ∧
    (∀x:SpecialLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) L,
      ScalarLabelFieldCentralizerR6.correctedSL L (scalarFrobenius F L) (commonLevel n) n alpha sigma c hfield x∈
        SpecialLinearWeightBlocksR6.specialCentralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L ↔
        x∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) L) ∧
    (∀ (A : Type) [CommRing A] (f : A ≃+* A),
      (∀x:GeneralLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A,
        WeightCentralizerSemilinearR6.reindex (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A
          (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) (commonLevel n) n alpha sigma c hfield)
          (GeneralLinearGroup.map f.toRingHom x)∈GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
          x∈GeneralLinearWeightCentralizerR6.centralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A) ∧
      (∀x:SpecialLinearGroup (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A,
        SpecialLinearCorrectedGraphR6.reindex (Index L (scalarFrobenius F L) (commonLevel n) n alpha) A
          (ScalarLabelFieldCentralizerR6.fieldIndex L (scalarFrobenius F L) (commonLevel n) n alpha sigma c hfield)
          (SpecialLinearGroup.map f.toRingHom x)∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A ↔
          x∈SpecialLinearWeightBlocksR6.specialCentralizer (Index L (scalarFrobenius F L) (commonLevel n) n alpha) (weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) A)) := by
  obtain ⟨hcard,hd,hk,hkr,hgen,hpow,⟨g,hfix⟩,⟨gGamma,hfixGamma⟩⟩ :=
    StandardLinearGraphPresentArithmeticR7.pureGraph_arithmetic F (Fin n) p hKL (by simpa using h3) f hq chi hgraph
  rw [StandardLinearNoGraphArithmeticR7.primeWord_pow] at hfix
  refine ⟨hk,hkr,gGamma,hfixGamma,?_⟩
  exact SourceLinearGraphFieldStabilityR6.coefficients_stabilize
    h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma g TAU hfix

end Feit.SourceLinearPureGraphFieldR7
