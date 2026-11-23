import Feit.SourceLinearPureGraphDefectsR7
import Feit.SourceAllPairExtensionR7
import Feit.PairedSourceExtensionR7
import Feit.MatrixPreferredFieldProjectionR7
import Feit.SourceLinearPrimeScalarR7
import Feit.SourceConjugateAllPairDefectsR7
import Feit.SourceLinearGraphFieldStabilityR6
import Feit.StandardLinearGraphPresentArithmeticR7

/-! Actual original pure-graph paired semidirect extension: algebraic corrections
remain explicit, and the finite projection records only the preferred word.
The quotient order is derived from the original stabilizer field image.

 Actual pure-graph stabilizer membership derives both original compensating
words. The field projection's canonical prime exponent then preserves the
SAME graph-chosen all-pair GL/SL centralizer on every coefficient algebra.
Orbit commutation is derived from source multiplicities by the reused theorem;
no commuting-pair, field stability or full-orbit replacement premise is supplied. -/
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
namespace Feit.SourceLinearPureGraphExtensionR7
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
local notation "r0" => Nat.card (StandardLinearGraphPresentArithmeticR7.fieldImage F (Fin n) p hKL ((Fintype.card_fin n).symm ▸ h3) chi)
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
theorem original_extension : 0<k0 ∧ k0*r0=f ∧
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
    orderedNorm (coefficientFrobenius (Fin n) L p k0) (SpecialLinearGroup.toGL y) r0∈image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H ∧
    ∃ hN : ((PairedSourceExtensionR7.B00 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) (image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Linear.graph F L n) (MatrixPrimeFinitePairsR7.Linear.frobenius F L n) (SpecialLinearGroup.toGL z)).subgroupOf (PairedSourceExtensionR7.B0 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) (image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k0) (MatrixPrimeFinitePairsR7.Linear.graph F L n) (MatrixPrimeFinitePairsR7.Linear.frobenius F L n) (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z))).Normal,
      letI := hN
      IsCyclic ((PairedSourceExtensionR7.B0 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) (image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k0) (MatrixPrimeFinitePairsR7.Linear.graph F L n) (MatrixPrimeFinitePairsR7.Linear.frobenius F L n) (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z)) ⧸ (PairedSourceExtensionR7.B00 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) (image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Linear.graph F L n) (MatrixPrimeFinitePairsR7.Linear.frobenius F L n) (SpecialLinearGroup.toGL z)).subgroupOf (PairedSourceExtensionR7.B0 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) (image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k0) (MatrixPrimeFinitePairsR7.Linear.graph F L n) (MatrixPrimeFinitePairsR7.Linear.frobenius F L n) (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z))) ∧ Nat.card ((PairedSourceExtensionR7.B0 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) (image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k0) (MatrixPrimeFinitePairsR7.Linear.graph F L n) (MatrixPrimeFinitePairsR7.Linear.frobenius F L n) (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z)) ⧸ (PairedSourceExtensionR7.B00 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) (image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Linear.graph F L n) (MatrixPrimeFinitePairsR7.Linear.frobenius F L n) (SpecialLinearGroup.toGL z)).subgroupOf (PairedSourceExtensionR7.B0 (MatrixPrimeFinitePairsR7.Linear.embedding F L n) (image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k0) (MatrixPrimeFinitePairsR7.Linear.graph F L n) (MatrixPrimeFinitePairsR7.Linear.frobenius F L n) (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z)))=r0 := by
  obtain ⟨hk,hkr,gGamma,hfixGamma,b,c,y,z,hy,hz,hsq,hcomm,hpow⟩ :=
    SourceLinearPureGraphDefectsR7.original_defects h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi hKL h3 f hq hgraph hLang
  let M0 := image F L (commonLevel n) n alpha (SourceLinearGraphDatumR6.weights h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H
  let j0 := MatrixPrimeFinitePairsR7.Linear.embedding F L n
  let a0 := MatrixPrimeFinitePairsR7.Linear.coefficient F L n p k0
  let t0 := MatrixPrimeFinitePairsR7.Linear.graph F L n
  let rF := MatrixPrimeFinitePairsR7.Linear.frobenius F L n
  have hEq := SourceLinearLangChoiceR6.conjugator_spec F L (commonLevel n) n alpha hn hLang
  have hnOld := SourceAllPairExtensionR7.Linear.field_normalizes F L (commonLevel n) n alpha H
    (SourceLinearGraphDatumR6.graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (SourceLinearGraphDatumR6.graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) p hEq k0 y z b.val⁻¹ c.val⁻¹ hy hz
  have hA := PairedSourceExtensionR7.field_normalizes j0 (MatrixPrimeFinitePairsR7.Linear.embedding_injective F L n) M0 a0 t0 rF
    (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) hnOld
  let hN := TwoStepWordExtensionR7.middle_normal (PairedSourceExtensionR7.embedded j0 M0)
    (⟨SpecialLinearGroup.toGL z,t0⟩ : EmbeddedAutomorphismPairsR7.Extension j0)
    (⟨1,rF⟩ : EmbeddedAutomorphismPairsR7.Extension j0)
    (⟨SpecialLinearGroup.toGL y,a0⟩ : EmbeddedAutomorphismPairsR7.Extension j0) hA
  letI : ((PairedSourceExtensionR7.B00 j0 M0 t0 rF (SpecialLinearGroup.toGL z)).subgroupOf
    (PairedSourceExtensionR7.B0 j0 M0 a0 t0 rF (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z))).Normal := hN
  have hpOld := SourceAllPairExtensionR7.Linear.power_mem F L (commonLevel n) n alpha H
    (SourceLinearGraphDatumR6.graphScalar h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (SourceLinearGraphDatumR6.graphInvariant h hb hJordan hGL hsep F L p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) p hEq k0 r0 f hkr hq y z b.val⁻¹ c.val⁻¹ hy hz
  have hp := PairedSourceExtensionR7.power_mem j0 (MatrixPrimeFinitePairsR7.Linear.embedding_injective F L n) M0 a0 t0 rF
    (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) r0 hpOld
  refine ⟨hk,hkr,gGamma,hfixGamma,b,c,y,z,hy,hz,hsq,hcomm,hpow,hN,?_,?_⟩
  · exact TwoStepWordExtensionR7.quotient_isCyclic _ _ _ _ hA
  · exact PairedSourceExtensionR7.quotient_card j0 (MatrixPrimeFinitePairsR7.Linear.embedding_injective F L n) M0 a0 t0 rF
      (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) hA (MatrixPreferredFieldProjectionR7.Linear.finiteFieldProjection F n p hKL h3)
      (MatrixPreferredFieldProjectionR7.Linear.graph_killed F L n p hKL h3)
      (MatrixPreferredFieldProjectionR7.Linear.frobenius_killed F L n p hKL h3) r0
      (MatrixPreferredFieldProjectionR7.Linear.coefficient_order F L n p hKL h3 f hq chi hgraph) hp
end Feit.SourceLinearPureGraphExtensionR7
