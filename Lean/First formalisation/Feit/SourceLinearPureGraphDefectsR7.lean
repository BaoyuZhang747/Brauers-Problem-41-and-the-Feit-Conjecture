import Feit.SourceLinearPrimeScalarR7
import Feit.SourceConjugateAllPairDefectsR7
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
namespace Feit.SourceLinearPureGraphDefectsR7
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


open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open FiniteTorusCharacterFourierR3 CorrectedAutomorphismNormR6
open SourceConjugateCentralizerLangR7.Linear
variable (hLang : FiniteClassicalLangStatementR6.LinearStatement F L)
local notation "H" => SourceLinearLangChoiceR6.conjugator F L (commonLevel n) n alpha hn hLang
local notation "S" => coordinate F L (commonLevel n) n alpha H (ScalarLabelProjectiveCentralizerR6.matrix L (scalarFrobenius F L) (commonLevel n) n alpha)
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

include hE2 hrho hchi hsep hGL hKL hPerfect hSimple hgraph hq h3 in
theorem original_defects : 0<k0 ∧ k0*r0=f ∧
    ∃ (gGamma : GeneralLinearGroup (Fin n) F),
    ∃ (hfixGamma : Irr.automorphism (LinearMatrixConjugationR3.specialLinear gGamma*
      StandardLinearAutomorphismsR3.graph F (Fin n)) chi=chi),
    ∃ (b c : fixedTorus (scalarFrobenius F L) 1), ∃ (y z : SpecialLinearGroup (Fin n) L),
    (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k0) S=
      GeneralLinearGroup.scalar _ b.val⁻¹*S ∧
    (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c.val⁻¹*S ∧
    SpecialLinearGroup.toGL z*GAMMA (SpecialLinearGroup.toGL z)∈image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H ∧
    SpecialLinearGroup.toGL y*coefficientFrobenius (Fin n) L p k0 (SpecialLinearGroup.toGL z)*
      (SpecialLinearGroup.toGL z*GAMMA (SpecialLinearGroup.toGL y))⁻¹∈image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H ∧
    orderedNorm (coefficientFrobenius (Fin n) L p k0) (SpecialLinearGroup.toGL y) r0∈image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H := by
  obtain ⟨hcard,hd,hk,hkr,hgen,hpow,⟨g,hfix⟩,⟨gGamma,hfixGamma⟩⟩ :=
    StandardLinearGraphPresentArithmeticR7.pureGraph_arithmetic F (Fin n) p hKL (by simpa using h3) f hq chi hgraph
  have heq : ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^k0).toRingEquiv=
      FinitePrimeWordEmbeddingR7.primeField F L p k0 := by
    apply RingEquiv.ext
    intro x
    change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F)^_) x=_
    rw [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,ZMod.card,
      FinitePrimeWordEmbeddingR7.primeField_apply]
  rw [StandardLinearNoGraphArithmeticR7.primeWord_pow,heq] at hfix
  obtain ⟨b,y,hy⟩ := SourceLinearPrimeScalarR7.prime_word h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang k0 false g hfix
  simp only [Bool.false_eq_true,ite_false,linearRoot,pow_zero,one_mul] at hy
  have hzero : LinearCoefficientAutomorphismsR3.specialLinear (n:=Fin n)
      (FinitePrimeWordEmbeddingR7.primeField F L p 0)=1 := by
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    ext i j
    change FinitePrimeWordEmbeddingR7.primeField F L p 0 ((x:Matrix (Fin n) (Fin n) F) i j)=_
    simp only [FinitePrimeWordEmbeddingR7.primeField_apply,pow_zero,pow_one]
    rfl
  obtain ⟨c,z,hz⟩ := SourceLinearPrimeScalarR7.prime_word h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hLang 0 true gGamma
    (by simpa only [ite_true,hzero,mul_one] using hfixGamma)
  simp only [ite_true,linearRoot,pow_one,coefficient_zero,mul_one] at hz
  refine ⟨hk,hkr,gGamma,hfixGamma,b,c,y,z,hy,hz,?_,?_,?_⟩
  · exact SourceConjugateAllPairDefectsR7.Linear.graph_square_mem F L (commonLevel n) n alpha H
      (SourceLinearGraphDatumR6.graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
      (SourceLinearGraphDatumR6.graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) z c.val⁻¹ hz
  · exact SourceConjugateAllPairDefectsR7.Linear.commutator_mem F L (commonLevel n) n alpha H
      (SourceLinearGraphDatumR6.graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
      (SourceLinearGraphDatumR6.graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
      (iterateFrobeniusEquiv L p k0) y z b.val⁻¹ c.val⁻¹ hy hz
  · exact SourceConjugateAllPairDefectsR7.Linear.field_power_mem F L (commonLevel n) n alpha H
      (SourceLinearGraphDatumR6.graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma)
      (SourceLinearGraphDatumR6.graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) p
      (SourceLinearLangChoiceR6.conjugator_spec F L (commonLevel n) n alpha hn hLang)
      k0 r0 f hkr hq y b.val⁻¹ hy
end Feit.SourceLinearPureGraphDefectsR7
