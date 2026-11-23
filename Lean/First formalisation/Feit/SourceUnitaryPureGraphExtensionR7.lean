import Feit.SourceUnitaryPureGraphDefectsR7
import Feit.SourceAllPairExtensionR7
import Feit.PairedSourceExtensionR7
import Feit.MatrixPreferredFieldProjectionR7
import Feit.SourceUnitaryPrimeFieldScalarR7
import Feit.SourceUnitaryPrimeScalarR7
import Feit.SourceConjugateAllPairDefectsR7
import Feit.SourceUnitaryGraphFieldStabilityR6
import Feit.StandardUnitaryGraphPresentArithmeticR7
import Feit.UnitaryPrimeWordEmbeddingR7

/-! Actual original pure-graph paired semidirect extension: algebraic corrections
remain explicit, and the finite projection records only the preferred word.
The quotient order is derived from the original stabilizer field image.

 Actual pure-graph stabilizer membership derives both original compensating
words. The field projection's canonical prime exponent then preserves the
SAME graph-chosen all-pair GL/SL centralizer on every coefficient algebra.
Orbit commutation is derived from source multiplicities by the reused theorem;
no commuting-pair, field stability or full-orbit replacement premise is supplied. -/
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped Classical BigOperators CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Feit.SourceUnitaryPureGraphExtensionR7
open Matrix ActualSourceScalarLabelsR5 FiniteTorusDualLabelsR3 FiniteMatrixPrimaryOrbitsR3
open NormalizedUnitarySourceCharacterInterfaceR6 SourcePacketCriterionR6
open ScalarLabelWeightedSupportR6 ScalarLabelProjectiveCentralizerR6
open SourceUnitaryGraphDatumR6 SpecialLinearCentralizerSchemeR6 SpecialLinearAmbientSchemeR6
open IntegerWeightSchemeCocharacterR6 WeightedScalarStabilizerR6

open FiniteUnitaryEigenKernelProfilesR3 CenteredStandardUnitaryGroupR3
open CenteredStandardSpecialUnitaryR3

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
  (hE2 : UnitaryPublishedEvaluation F K L hquad e p psi h hb hJordan (actualUnitaryTorusCoordinates F K L hquad e hGrove) U)
  (n : ℕ) (hn : 0<n) (alpha : UnitaryScalarLabels F L n)
  (rho : Irr (standardGU F K hquad n)) (hrho : rho=U.character n hn alpha)
  (chi : Irr (standardSU F K hquad n))
  (hchi : Irr.LiesAbove (toGU F K hquad n) chi rho)

variable [Algebra (ZMod p) K]
  (hKL : StandardUnitaryQuotientGenerationInputR3.QuotientGenerationInput)
  [hPerfect : Group.IsPerfect (standardSU F K hquad n)]
  [hSimple : IsSimpleGroup (StandardUnitaryQuotientGenerationInputR3.centralQuotient F K hquad n)]
  (h3 : 3≤n) (f : ℕ) (hq : Nat.card F=p^f)
  (hgraph : SourceUnitaryActionOuterR7.projection F K hquad n (StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n)∈
    StandardUnitaryStabilizerImageR7.image F K hquad n chi)
local notation "r0" => Nat.card (StandardUnitaryGraphPresentArithmeticR7.fieldQuotient F K hquad n chi hgraph)
local notation "k0" => f/r0
local notation "TAU" => UnitaryPrimeWordEmbeddingR7.primeRing F K hquad p k0

local instance torusFintype : Fintype (FiniteTorusCharacterFourierR3.fixedTorus
    (inverseFrobenius F L) (commonLevel n)) := Fintype.ofFinite _

open MatrixGraphFrobeniusR3 MatrixPrimeFrobeniusR6 MatrixGraphFrobeniusRootsR6
open FiniteTorusCharacterFourierR3 CorrectedAutomorphismNormR6
open SourceConjugateCentralizerLangR7.Unitary
variable (hLang : FiniteClassicalLangStatementR6.UnitaryStatement F L)
local notation "H" => SourceUnitaryLangDescentR6.solution F L (commonLevel n) n alpha hn hLang
local notation "S" => coordinate F L (commonLevel n) n alpha H (ScalarLabelProjectiveCentralizerR6.matrix L (inverseFrobenius F L) (commonLevel n) n alpha)
local notation "GAMMA" => (inverseTranspose (I:=Fin n) (K:=L))

include hE2 hrho hchi hsep hGU hKL hPerfect hSimple hgraph hq h3 in
theorem original_extension : 0<k0 ∧ k0*r0=f ∧
    ∃ (gGamma : standardGU F K hquad n),
    ∃ (hfixGamma : Irr.automorphism (StandardSpecialUnitaryAutomorphismsR3.conjugation F K hquad n gGamma*
      StandardSpecialUnitaryAutomorphismsR3.graph F K hquad n) chi=chi),
    ∃ (b c : fixedTorus (inverseFrobenius F L) 1), ∃ (y z : SpecialLinearGroup (Fin n) L),
    (MulAut.conj (SpecialLinearGroup.toGL y)*coefficientFrobenius (Fin n) L p k0) S=
      GeneralLinearGroup.scalar _ b.val⁻¹*S ∧
    (MulAut.conj (SpecialLinearGroup.toGL z)*GAMMA) S=GeneralLinearGroup.scalar _ c.val⁻¹*S ∧
    SpecialLinearGroup.toGL z*GAMMA (SpecialLinearGroup.toGL z)∈image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H ∧
    SpecialLinearGroup.toGL y*coefficientFrobenius (Fin n) L p k0 (SpecialLinearGroup.toGL z)*
      (SpecialLinearGroup.toGL z*GAMMA (SpecialLinearGroup.toGL y))⁻¹∈image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H ∧
    orderedNorm (coefficientFrobenius (Fin n) L p k0) (SpecialLinearGroup.toGL y) r0*
      (SpecialLinearGroup.toGL z)⁻¹∈image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H ∧
    ∃ hN : ((PairedSourceExtensionR7.B00 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) (image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) (MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n) (SpecialLinearGroup.toGL z)).subgroupOf (PairedSourceExtensionR7.B0 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) (image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k0) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) (MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n) (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z))).Normal,
      letI := hN
      IsCyclic ((PairedSourceExtensionR7.B0 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) (image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k0) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) (MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n) (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z)) ⧸ (PairedSourceExtensionR7.B00 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) (image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) (MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n) (SpecialLinearGroup.toGL z)).subgroupOf (PairedSourceExtensionR7.B0 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) (image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k0) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) (MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n) (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z))) ∧ Nat.card ((PairedSourceExtensionR7.B0 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) (image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k0) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) (MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n) (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z)) ⧸ (PairedSourceExtensionR7.B00 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) (image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) (MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n) (SpecialLinearGroup.toGL z)).subgroupOf (PairedSourceExtensionR7.B0 (MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n) (image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H) (MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k0) (MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n) (MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n) (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z)))=r0 := by
  obtain ⟨hk,hkr,gGamma,hfixGamma,b,c,y,z,hy,hz,hsq,hcomm,hpow⟩ :=
    SourceUnitaryPureGraphDefectsR7.original_defects h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi hKL h3 f hq hgraph hLang
  let M0 := image F L (commonLevel n) n alpha (SourceUnitaryGraphDatumR6.weights h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) H
  let j0 := MatrixPrimeFinitePairsR7.Unitary.embedding F K L hquad e n
  let a0 := MatrixPrimeFinitePairsR7.Unitary.coefficient F K L hquad e n p k0
  let t0 := MatrixPrimeFinitePairsR7.Unitary.graph F K L hquad e n
  let rF := MatrixPrimeFinitePairsR7.Unitary.frobenius F K L hquad e n
  have hEq := SourceUnitaryLangDescentR6.solution_equation F L (commonLevel n) n alpha hn hLang
  have hnOld := SourceAllPairExtensionR7.Unitary.field_normalizes F L (commonLevel n) n alpha H
    (SourceUnitaryGraphDatumR6.graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (SourceUnitaryGraphDatumR6.graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) p hEq k0 y z b.val⁻¹ c.val⁻¹ hy hz
  have hA := PairedSourceExtensionR7.field_normalizes j0 (MatrixPrimeFinitePairsR7.Unitary.embedding_injective F K L hquad e n) M0 a0 t0 rF
    (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) hnOld
  let hN := TwoStepWordExtensionR7.middle_normal (PairedSourceExtensionR7.embedded j0 M0)
    (⟨SpecialLinearGroup.toGL z,t0⟩ : EmbeddedAutomorphismPairsR7.Extension j0)
    (⟨1,rF⟩ : EmbeddedAutomorphismPairsR7.Extension j0)
    (⟨SpecialLinearGroup.toGL y,a0⟩ : EmbeddedAutomorphismPairsR7.Extension j0) hA
  letI : ((PairedSourceExtensionR7.B00 j0 M0 t0 rF (SpecialLinearGroup.toGL z)).subgroupOf
    (PairedSourceExtensionR7.B0 j0 M0 a0 t0 rF (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z))).Normal := hN
  have hpOld := SourceAllPairExtensionR7.Unitary.power_mem F L (commonLevel n) n alpha H
    (SourceUnitaryGraphDatumR6.graphScalar h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) (SourceUnitaryGraphDatumR6.graphInvariant h hb hJordan hGU hsep F K L hquad e hGrove p psi U hE2 n hn alpha rho hrho chi hchi gGamma hfixGamma) p hEq k0 r0 f hkr hq y z b.val⁻¹ c.val⁻¹ hy hz
  have hp := PairedSourceExtensionR7.power_mem j0 (MatrixPrimeFinitePairsR7.Unitary.embedding_injective F K L hquad e n) M0 a0 t0 rF
    (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) r0 hpOld
  refine ⟨hk,hkr,gGamma,hfixGamma,b,c,y,z,hy,hz,hsq,hcomm,hpow,hN,?_,?_⟩
  · exact TwoStepWordExtensionR7.quotient_isCyclic _ _ _ _ hA
  · exact PairedSourceExtensionR7.quotient_card j0 (MatrixPrimeFinitePairsR7.Unitary.embedding_injective F K L hquad e n) M0 a0 t0 rF
      (SpecialLinearGroup.toGL y) (SpecialLinearGroup.toGL z) hA (MatrixPreferredFieldProjectionR7.Unitary.finiteFieldProjection F K hquad n)
      (MatrixPreferredFieldProjectionR7.Unitary.graph_killed F K L hquad e n)
      (MatrixPreferredFieldProjectionR7.Unitary.frobenius_killed F K L hquad e n) r0
      (MatrixPreferredFieldProjectionR7.Unitary.coefficient_order F K L hquad e n p hKL h3 f hq chi hgraph) hp
end Feit.SourceUnitaryPureGraphExtensionR7
